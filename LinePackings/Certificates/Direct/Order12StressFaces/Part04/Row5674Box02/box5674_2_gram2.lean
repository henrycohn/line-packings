module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.Bounds

/-! # Gram checks for row 5674 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_2_gram2_run : box5674_2_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram1_left

private def box5674_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram1_left 0 0 3 9 (-130351717463337) false).map Grid.toRows)
private def box5674_2_gram2_left : Option (Grid 12) := box5674_2_gram2_leftRows.map Grid.ofRows
private theorem box5674_2_gram2_left_eq : splitChild? row5674Orientation.signs box5674_2_gram1_left 0 0 3 9 (-130351717463337) false = box5674_2_gram2_left := by decide +kernel

private def box5674_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram1_left 0 0 3 9 (-130351717463337) true).map Grid.toRows)
private def box5674_2_gram2_right : Option (Grid 12) := box5674_2_gram2_rightRows.map Grid.ofRows
private theorem box5674_2_gram2_right_eq : splitChild? row5674Orientation.signs box5674_2_gram1_left 0 0 3 9 (-130351717463337) true = box5674_2_gram2_right := by decide +kernel

private theorem box5674_2_gram3_run : box5674_2_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram2_left

private def box5674_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram2_left 0 0 7 9 (-157610525625456) false).map Grid.toRows)
private def box5674_2_gram3_left : Option (Grid 12) := box5674_2_gram3_leftRows.map Grid.ofRows
private theorem box5674_2_gram3_left_eq : splitChild? row5674Orientation.signs box5674_2_gram2_left 0 0 7 9 (-157610525625456) false = box5674_2_gram3_left := by decide +kernel

private def box5674_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram2_left 0 0 7 9 (-157610525625456) true).map Grid.toRows)
private def box5674_2_gram3_right : Option (Grid 12) := box5674_2_gram3_rightRows.map Grid.ofRows
private theorem box5674_2_gram3_right_eq : splitChild? row5674Orientation.signs box5674_2_gram2_left 0 0 7 9 (-157610525625456) true = box5674_2_gram3_right := by decide +kernel

private def box5674_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397))).map Grid.toRows)
private def box5674_2_gram4_run0 : Option (Grid 12) := box5674_2_gram4_run0Rows.map Grid.ofRows
private theorem box5674_2_gram4_run0_eq : (box5674_2_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397)) = box5674_2_gram4_run0 := by decide +kernel

private theorem box5674_2_gram4_run : box5674_2_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397) = box5674_2_gram4_run0 :=
  box5674_2_gram4_run0_eq

private def box5674_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram4_run0 0 0 1 9 (60333092601589) false).map Grid.toRows)
private def box5674_2_gram4_left : Option (Grid 12) := box5674_2_gram4_leftRows.map Grid.ofRows
private theorem box5674_2_gram4_left_eq : splitChild? row5674Orientation.signs box5674_2_gram4_run0 0 0 1 9 (60333092601589) false = box5674_2_gram4_left := by decide +kernel

private def box5674_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram4_run0 0 0 1 9 (60333092601589) true).map Grid.toRows)
private def box5674_2_gram4_right : Option (Grid 12) := box5674_2_gram4_rightRows.map Grid.ofRows
private theorem box5674_2_gram4_right_eq : splitChild? row5674Orientation.signs box5674_2_gram4_run0 0 0 1 9 (60333092601589) true = box5674_2_gram4_right := by decide +kernel

private def box5674_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram4_left.bind (run row5674Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5674_2_gram5_run0 : Option (Grid 12) := box5674_2_gram5_run0Rows.map Grid.ofRows
private theorem box5674_2_gram5_run0_eq : (box5674_2_gram4_left.bind (run row5674Orientation.signs 1 0x9261)) = box5674_2_gram5_run0 := by decide +kernel

private theorem box5674_2_gram5_run : box5674_2_gram4_left.bind (run row5674Orientation.signs 1 0x9261) = box5674_2_gram5_run0 :=
  box5674_2_gram5_run0_eq

private def box5674_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram5_run0 0 0 3 9 (-167623954161325) false).map Grid.toRows)
private def box5674_2_gram5_left : Option (Grid 12) := box5674_2_gram5_leftRows.map Grid.ofRows
private theorem box5674_2_gram5_left_eq : splitChild? row5674Orientation.signs box5674_2_gram5_run0 0 0 3 9 (-167623954161325) false = box5674_2_gram5_left := by decide +kernel

private def box5674_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram5_run0 0 0 3 9 (-167623954161325) true).map Grid.toRows)
private def box5674_2_gram5_right : Option (Grid 12) := box5674_2_gram5_rightRows.map Grid.ofRows
private theorem box5674_2_gram5_right_eq : splitChild? row5674Orientation.signs box5674_2_gram5_run0 0 0 3 9 (-167623954161325) true = box5674_2_gram5_right := by decide +kernel

private def box5674_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram5_left.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_2_gram6_run0 : Option (Grid 12) := box5674_2_gram6_run0Rows.map Grid.ofRows
private theorem box5674_2_gram6_run0_eq : (box5674_2_gram5_left.bind (run row5674Orientation.signs 1 0x9063)) = box5674_2_gram6_run0 := by decide +kernel

private theorem box5674_2_gram6_run : box5674_2_gram5_left.bind (run row5674Orientation.signs 1 0x9063) = box5674_2_gram6_run0 :=
  box5674_2_gram6_run0_eq

private def box5674_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram6_run0 0 0 7 9 (-181253358242384) false).map Grid.toRows)
private def box5674_2_gram6_left : Option (Grid 12) := box5674_2_gram6_leftRows.map Grid.ofRows
private theorem box5674_2_gram6_left_eq : splitChild? row5674Orientation.signs box5674_2_gram6_run0 0 0 7 9 (-181253358242384) false = box5674_2_gram6_left := by decide +kernel

private def box5674_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram6_run0 0 0 7 9 (-181253358242384) true).map Grid.toRows)
private def box5674_2_gram6_right : Option (Grid 12) := box5674_2_gram6_rightRows.map Grid.ofRows
private theorem box5674_2_gram6_right_eq : splitChild? row5674Orientation.signs box5674_2_gram6_run0 0 0 7 9 (-181253358242384) true = box5674_2_gram6_right := by decide +kernel

private def box5674_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram6_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_2_gram7_run0 : Option (Grid 12) := box5674_2_gram7_run0Rows.map Grid.ofRows
private theorem box5674_2_gram7_run0_eq : (box5674_2_gram6_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_2_gram7_run0 := by decide +kernel

private theorem box5674_2_gram7_run : box5674_2_gram6_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_2_gram7_run0 :=
  box5674_2_gram7_run0_eq

def box5674_2_gram7 : Tree 12 := .close 1 0x7394
private theorem box5674_2_gram7_checked : box5674_2_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram7_run (by decide +kernel)

private def box5674_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram6_right.bind (run row5674Orientation.signs 3 0xa063a697a397))).map Grid.toRows)
private def box5674_2_gram8_run0 : Option (Grid 12) := box5674_2_gram8_run0Rows.map Grid.ofRows
private theorem box5674_2_gram8_run0_eq : (box5674_2_gram6_right.bind (run row5674Orientation.signs 3 0xa063a697a397)) = box5674_2_gram8_run0 := by decide +kernel

private theorem box5674_2_gram8_run : box5674_2_gram6_right.bind (run row5674Orientation.signs 3 0xa063a697a397) = box5674_2_gram8_run0 :=
  box5674_2_gram8_run0_eq

private def box5674_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram8_run0 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5674_2_gram8_left : Option (Grid 12) := box5674_2_gram8_leftRows.map Grid.ofRows
private theorem box5674_2_gram8_left_eq : splitChild? row5674Orientation.signs box5674_2_gram8_run0 0 0 1 9 (38043311262737) false = box5674_2_gram8_left := by decide +kernel

private def box5674_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram8_run0 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5674_2_gram8_right : Option (Grid 12) := box5674_2_gram8_rightRows.map Grid.ofRows
private theorem box5674_2_gram8_right_eq : splitChild? row5674Orientation.signs box5674_2_gram8_run0 0 0 1 9 (38043311262737) true = box5674_2_gram8_right := by decide +kernel

private def box5674_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram8_left.bind (run row5674Orientation.signs 7 0x972072a990a7a097a09292619031))).map Grid.toRows)
private def box5674_2_gram9_run0 : Option (Grid 12) := box5674_2_gram9_run0Rows.map Grid.ofRows
private theorem box5674_2_gram9_run0_eq : (box5674_2_gram8_left.bind (run row5674Orientation.signs 7 0x972072a990a7a097a09292619031)) = box5674_2_gram9_run0 := by decide +kernel

private theorem box5674_2_gram9_run : box5674_2_gram8_left.bind (run row5674Orientation.signs 7 0x972072a990a7a097a09292619031) = box5674_2_gram9_run0 :=
  box5674_2_gram9_run0_eq

def box5674_2_gram9 : Tree 12 := .close 7 0x972072a990a7a097a09292619031
private theorem box5674_2_gram9_checked : box5674_2_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram9_run (by decide +kernel)

private def box5674_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram8_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_2_gram10_run0 : Option (Grid 12) := box5674_2_gram10_run0Rows.map Grid.ofRows
private theorem box5674_2_gram10_run0_eq : (box5674_2_gram8_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_2_gram10_run0 := by decide +kernel

private theorem box5674_2_gram10_run : box5674_2_gram8_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_2_gram10_run0 :=
  box5674_2_gram10_run0_eq

def box5674_2_gram10 : Tree 12 := .close 1 0x9031
private theorem box5674_2_gram10_checked : box5674_2_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram10_run (by decide +kernel)

def box5674_2_gram8 : Tree 12 := .split 3 0xa063a697a397 1 9 (38043311262737) box5674_2_gram9 box5674_2_gram10
private theorem box5674_2_gram8_checked : box5674_2_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram8_run box5674_2_gram8_left_eq box5674_2_gram8_right_eq box5674_2_gram9_checked box5674_2_gram10_checked

def box5674_2_gram6 : Tree 12 := .split 1 0x9063 7 9 (-181253358242384) box5674_2_gram7 box5674_2_gram8
private theorem box5674_2_gram6_checked : box5674_2_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram6_run box5674_2_gram6_left_eq box5674_2_gram6_right_eq box5674_2_gram7_checked box5674_2_gram8_checked

private def box5674_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram5_right.bind (run row5674Orientation.signs 8 0x72a9a295b263a06395b8a397a6939063b932))).map Grid.toRows)
private def box5674_2_gram11_run0 : Option (Grid 12) := box5674_2_gram11_run0Rows.map Grid.ofRows
private theorem box5674_2_gram11_run0_eq : (box5674_2_gram5_right.bind (run row5674Orientation.signs 8 0x72a9a295b263a06395b8a397a6939063b932)) = box5674_2_gram11_run0 := by decide +kernel

private def box5674_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram11_run0.bind (run row5674Orientation.signs 1 0x72a9))).map Grid.toRows)
private def box5674_2_gram11_run8 : Option (Grid 12) := box5674_2_gram11_run8Rows.map Grid.ofRows
private theorem box5674_2_gram11_run8_eq : (box5674_2_gram11_run0.bind (run row5674Orientation.signs 1 0x72a9)) = box5674_2_gram11_run8 := by decide +kernel

private theorem box5674_2_gram11_run : box5674_2_gram5_right.bind (run row5674Orientation.signs 9 0x72a9a295b263a06395b8a397a6939063b932) = box5674_2_gram11_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x72a9a295b263a06395b8a397a6939063b932 box5674_2_gram11_run0_eq (box5674_2_gram11_run8_eq)

private def box5674_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram11_run8 0 0 7 9 (-181253358242384) false).map Grid.toRows)
private def box5674_2_gram11_left : Option (Grid 12) := box5674_2_gram11_leftRows.map Grid.ofRows
private theorem box5674_2_gram11_left_eq : splitChild? row5674Orientation.signs box5674_2_gram11_run8 0 0 7 9 (-181253358242384) false = box5674_2_gram11_left := by decide +kernel

private def box5674_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram11_run8 0 0 7 9 (-181253358242384) true).map Grid.toRows)
private def box5674_2_gram11_right : Option (Grid 12) := box5674_2_gram11_rightRows.map Grid.ofRows
private theorem box5674_2_gram11_right_eq : splitChild? row5674Orientation.signs box5674_2_gram11_run8 0 0 7 9 (-181253358242384) true = box5674_2_gram11_right := by decide +kernel

private def box5674_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram11_left.bind (run row5674Orientation.signs 8 0x21b6b184b2a3ba932173714343a972a9b4987498a3978197b396719498747490))).map Grid.toRows)
private def box5674_2_gram12_run0 : Option (Grid 12) := box5674_2_gram12_run0Rows.map Grid.ofRows
private theorem box5674_2_gram12_run0_eq : (box5674_2_gram11_left.bind (run row5674Orientation.signs 8 0x21b6b184b2a3ba932173714343a972a9b4987498a3978197b396719498747490)) = box5674_2_gram12_run0 := by decide +kernel

private def box5674_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram12_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2a3ba932173714343a972a9))).map Grid.toRows)
private def box5674_2_gram12_run8 : Option (Grid 12) := box5674_2_gram12_run8Rows.map Grid.ofRows
private theorem box5674_2_gram12_run8_eq : (box5674_2_gram12_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2a3ba932173714343a972a9)) = box5674_2_gram12_run8 := by decide +kernel

private theorem box5674_2_gram12_run : box5674_2_gram11_left.bind (run row5674Orientation.signs 16 0x21b6b184b2a3ba932173714343a972a9b4987498a3978197b396719498747490) = box5674_2_gram12_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x21b6b184b2a3ba932173714343a972a9b4987498a3978197b396719498747490 box5674_2_gram12_run0_eq (box5674_2_gram12_run8_eq)

def box5674_2_gram12 : Tree 12 := .close 16 0x21b6b184b2a3ba932173714343a972a9b4987498a3978197b396719498747490
private theorem box5674_2_gram12_checked : box5674_2_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram12_run (by decide +kernel)

private def box5674_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram11_right.bind (run row5674Orientation.signs 8 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3ba93a120a397a297a097b3967293b932))).map Grid.toRows)
private def box5674_2_gram13_run0 : Option (Grid 12) := box5674_2_gram13_run0Rows.map Grid.ofRows
private theorem box5674_2_gram13_run0_eq : (box5674_2_gram11_right.bind (run row5674Orientation.signs 8 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3ba93a120a397a297a097b3967293b932)) = box5674_2_gram13_run0 := by decide +kernel

private def box5674_2_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram13_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3))).map Grid.toRows)
private def box5674_2_gram13_run8 : Option (Grid 12) := box5674_2_gram13_run8Rows.map Grid.ofRows
private theorem box5674_2_gram13_run8_eq : (box5674_2_gram13_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3)) = box5674_2_gram13_run8 := by decide +kernel

private def box5674_2_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram13_run8.bind (run row5674Orientation.signs 2 0x92a5a2b3))).map Grid.toRows)
private def box5674_2_gram13_run16 : Option (Grid 12) := box5674_2_gram13_run16Rows.map Grid.ofRows
private theorem box5674_2_gram13_run16_eq : (box5674_2_gram13_run8.bind (run row5674Orientation.signs 2 0x92a5a2b3)) = box5674_2_gram13_run16 := by decide +kernel

private theorem box5674_2_gram13_run : box5674_2_gram11_right.bind (run row5674Orientation.signs 18 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3ba93a120a397a297a097b3967293b932) = box5674_2_gram13_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3ba93a120a397a297a097b3967293b932 box5674_2_gram13_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3 box5674_2_gram13_run8_eq (box5674_2_gram13_run16_eq))

def box5674_2_gram13 : Tree 12 := .close 18 0x92a5a2b3952151a951b3b162ba52a132a2b3b2a3ba93a120a397a297a097b3967293b932
private theorem box5674_2_gram13_checked : box5674_2_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram13_run (by decide +kernel)

def box5674_2_gram11 : Tree 12 := .split 9 0x72a9a295b263a06395b8a397a6939063b932 7 9 (-181253358242384) box5674_2_gram12 box5674_2_gram13
private theorem box5674_2_gram11_checked : box5674_2_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram11_run box5674_2_gram11_left_eq box5674_2_gram11_right_eq box5674_2_gram12_checked box5674_2_gram13_checked

def box5674_2_gram5 : Tree 12 := .split 1 0x9261 3 9 (-167623954161325) box5674_2_gram6 box5674_2_gram11
private theorem box5674_2_gram5_checked : box5674_2_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram5_run box5674_2_gram5_left_eq box5674_2_gram5_right_eq box5674_2_gram6_checked box5674_2_gram11_checked

private def box5674_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram4_right.bind (run row5674Orientation.signs 7 0x8192824142904031906343919321))).map Grid.toRows)
private def box5674_2_gram14_run0 : Option (Grid 12) := box5674_2_gram14_run0Rows.map Grid.ofRows
private theorem box5674_2_gram14_run0_eq : (box5674_2_gram4_right.bind (run row5674Orientation.signs 7 0x8192824142904031906343919321)) = box5674_2_gram14_run0 := by decide +kernel

private theorem box5674_2_gram14_run : box5674_2_gram4_right.bind (run row5674Orientation.signs 7 0x8192824142904031906343919321) = box5674_2_gram14_run0 :=
  box5674_2_gram14_run0_eq

private def box5674_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram14_run0 0 0 3 9 (-159323973393902) false).map Grid.toRows)
private def box5674_2_gram14_left : Option (Grid 12) := box5674_2_gram14_leftRows.map Grid.ofRows
private theorem box5674_2_gram14_left_eq : splitChild? row5674Orientation.signs box5674_2_gram14_run0 0 0 3 9 (-159323973393902) false = box5674_2_gram14_left := by decide +kernel

private def box5674_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram14_run0 0 0 3 9 (-159323973393902) true).map Grid.toRows)
private def box5674_2_gram14_right : Option (Grid 12) := box5674_2_gram14_rightRows.map Grid.ofRows
private theorem box5674_2_gram14_right_eq : splitChild? row5674Orientation.signs box5674_2_gram14_run0 0 0 3 9 (-159323973393902) true = box5674_2_gram14_right := by decide +kernel

private def box5674_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram14_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_2_gram15_run0 : Option (Grid 12) := box5674_2_gram15_run0Rows.map Grid.ofRows
private theorem box5674_2_gram15_run0_eq : (box5674_2_gram14_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_2_gram15_run0 := by decide +kernel

private theorem box5674_2_gram15_run : box5674_2_gram14_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_2_gram15_run0 :=
  box5674_2_gram15_run0_eq

def box5674_2_gram15 : Tree 12 := .close 1 0x9031
private theorem box5674_2_gram15_checked : box5674_2_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram15_run (by decide +kernel)

private def box5674_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram14_right.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b93240918241429095b8a397b396b2939063b932))).map Grid.toRows)
private def box5674_2_gram16_run0 : Option (Grid 12) := box5674_2_gram16_run0Rows.map Grid.ofRows
private theorem box5674_2_gram16_run0_eq : (box5674_2_gram14_right.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b93240918241429095b8a397b396b2939063b932)) = box5674_2_gram16_run0 := by decide +kernel

private def box5674_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram16_run0.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b9324091))).map Grid.toRows)
private def box5674_2_gram16_run8 : Option (Grid 12) := box5674_2_gram16_run8Rows.map Grid.ofRows
private theorem box5674_2_gram16_run8_eq : (box5674_2_gram16_run0.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b9324091)) = box5674_2_gram16_run8 := by decide +kernel

private def box5674_2_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram16_run8.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490))).map Grid.toRows)
private def box5674_2_gram16_run16 : Option (Grid 12) := box5674_2_gram16_run16Rows.map Grid.ofRows
private theorem box5674_2_gram16_run16_eq : (box5674_2_gram16_run8.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490)) = box5674_2_gram16_run16 := by decide +kernel

private def box5674_2_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram16_run16.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396))).map Grid.toRows)
private def box5674_2_gram16_run24 : Option (Grid 12) := box5674_2_gram16_run24Rows.map Grid.ofRows
private theorem box5674_2_gram16_run24_eq : (box5674_2_gram16_run16.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396)) = box5674_2_gram16_run24 := by decide +kernel

private def box5674_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram16_run24.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b793))).map Grid.toRows)
private def box5674_2_gram16_run32 : Option (Grid 12) := box5674_2_gram16_run32Rows.map Grid.ofRows
private theorem box5674_2_gram16_run32_eq : (box5674_2_gram16_run24.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b793)) = box5674_2_gram16_run32 := by decide +kernel

private def box5674_2_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram16_run32.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291))).map Grid.toRows)
private def box5674_2_gram16_run40 : Option (Grid 12) := box5674_2_gram16_run40Rows.map Grid.ofRows
private theorem box5674_2_gram16_run40_eq : (box5674_2_gram16_run32.bind (run row5674Orientation.signs 8 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291)) = box5674_2_gram16_run40 := by decide +kernel

private def box5674_2_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram16_run40.bind (run row5674Orientation.signs 6 0xba32b26132612130321021b6))).map Grid.toRows)
private def box5674_2_gram16_run48 : Option (Grid 12) := box5674_2_gram16_run48Rows.map Grid.ofRows
private theorem box5674_2_gram16_run48_eq : (box5674_2_gram16_run40.bind (run row5674Orientation.signs 6 0xba32b26132612130321021b6)) = box5674_2_gram16_run48 := by decide +kernel

private theorem box5674_2_gram16_run : box5674_2_gram14_right.bind (run row5674Orientation.signs 54 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b93240918241429095b8a397b396b2939063b932) = box5674_2_gram16_run48 :=
  run_from_eq row5674Orientation.signs 8 46 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b93240918241429095b8a397b396b2939063b932 box5674_2_gram16_run0_eq (run_from_eq row5674Orientation.signs 8 38 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b9324091 box5674_2_gram16_run8_eq (run_from_eq row5674Orientation.signs 8 30 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490 box5674_2_gram16_run16_eq (run_from_eq row5674Orientation.signs 8 22 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396 box5674_2_gram16_run24_eq (run_from_eq row5674Orientation.signs 8 14 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b793 box5674_2_gram16_run32_eq (run_from_eq row5674Orientation.signs 8 6 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291 box5674_2_gram16_run40_eq (box5674_2_gram16_run48_eq))))))

def box5674_2_gram16 : Tree 12 := .close 54 0xba32b26132612130321021b6b396a295b184a2b395a28192ba528291b231b921b470a295b184a2b3ba93b79395a28192b162b06282919870b470b396b2a3ba93b793b062b932804180317490b396a295a2b3b2a3ba93a293b93240918241429095b8a397b396b2939063b932
private theorem box5674_2_gram16_checked : box5674_2_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram16_run (by decide +kernel)

def box5674_2_gram14 : Tree 12 := .split 7 0x8192824142904031906343919321 3 9 (-159323973393902) box5674_2_gram15 box5674_2_gram16
private theorem box5674_2_gram14_checked : box5674_2_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram14_run box5674_2_gram14_left_eq box5674_2_gram14_right_eq box5674_2_gram15_checked box5674_2_gram16_checked

def box5674_2_gram4 : Tree 12 := .split 2 0x98a7a397 1 9 (60333092601589) box5674_2_gram5 box5674_2_gram14
private theorem box5674_2_gram4_checked : box5674_2_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram4_run box5674_2_gram4_left_eq box5674_2_gram4_right_eq box5674_2_gram5_checked box5674_2_gram14_checked

private theorem box5674_2_gram17_run : box5674_2_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_2_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_2_gram3_right

private def box5674_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram3_right 0 0 1 9 (60333092601589) false).map Grid.toRows)
private def box5674_2_gram17_left : Option (Grid 12) := box5674_2_gram17_leftRows.map Grid.ofRows
private theorem box5674_2_gram17_left_eq : splitChild? row5674Orientation.signs box5674_2_gram3_right 0 0 1 9 (60333092601589) false = box5674_2_gram17_left := by decide +kernel

private def box5674_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram3_right 0 0 1 9 (60333092601589) true).map Grid.toRows)
private def box5674_2_gram17_right : Option (Grid 12) := box5674_2_gram17_rightRows.map Grid.ofRows
private theorem box5674_2_gram17_right_eq : splitChild? row5674Orientation.signs box5674_2_gram3_right 0 0 1 9 (60333092601589) true = box5674_2_gram17_right := by decide +kernel

private def box5674_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram17_left.bind (run row5674Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5674_2_gram18_run0 : Option (Grid 12) := box5674_2_gram18_run0Rows.map Grid.ofRows
private theorem box5674_2_gram18_run0_eq : (box5674_2_gram17_left.bind (run row5674Orientation.signs 1 0x9261)) = box5674_2_gram18_run0 := by decide +kernel

private theorem box5674_2_gram18_run : box5674_2_gram17_left.bind (run row5674Orientation.signs 1 0x9261) = box5674_2_gram18_run0 :=
  box5674_2_gram18_run0_eq

private def box5674_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram18_run0 0 0 3 9 (-167623954161325) false).map Grid.toRows)
private def box5674_2_gram18_left : Option (Grid 12) := box5674_2_gram18_leftRows.map Grid.ofRows
private theorem box5674_2_gram18_left_eq : splitChild? row5674Orientation.signs box5674_2_gram18_run0 0 0 3 9 (-167623954161325) false = box5674_2_gram18_left := by decide +kernel

private def box5674_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram18_run0 0 0 3 9 (-167623954161325) true).map Grid.toRows)
private def box5674_2_gram18_right : Option (Grid 12) := box5674_2_gram18_rightRows.map Grid.ofRows
private theorem box5674_2_gram18_right_eq : splitChild? row5674Orientation.signs box5674_2_gram18_run0 0 0 3 9 (-167623954161325) true = box5674_2_gram18_right := by decide +kernel

private def box5674_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram18_left.bind (run row5674Orientation.signs 8 0xa29772a9a29595a2a29772a992619031429091737163a06340317290a697a397769390634391))).map Grid.toRows)
private def box5674_2_gram19_run0 : Option (Grid 12) := box5674_2_gram19_run0Rows.map Grid.ofRows
private theorem box5674_2_gram19_run0_eq : (box5674_2_gram18_left.bind (run row5674Orientation.signs 8 0xa29772a9a29595a2a29772a992619031429091737163a06340317290a697a397769390634391)) = box5674_2_gram19_run0 := by decide +kernel

private def box5674_2_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram19_run0.bind (run row5674Orientation.signs 8 0xa29772a9a29595a2a29772a992619031429091737163))).map Grid.toRows)
private def box5674_2_gram19_run8 : Option (Grid 12) := box5674_2_gram19_run8Rows.map Grid.ofRows
private theorem box5674_2_gram19_run8_eq : (box5674_2_gram19_run0.bind (run row5674Orientation.signs 8 0xa29772a9a29595a2a29772a992619031429091737163)) = box5674_2_gram19_run8 := by decide +kernel

private def box5674_2_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram19_run8.bind (run row5674Orientation.signs 3 0xa29772a9a295))).map Grid.toRows)
private def box5674_2_gram19_run16 : Option (Grid 12) := box5674_2_gram19_run16Rows.map Grid.ofRows
private theorem box5674_2_gram19_run16_eq : (box5674_2_gram19_run8.bind (run row5674Orientation.signs 3 0xa29772a9a295)) = box5674_2_gram19_run16 := by decide +kernel

private theorem box5674_2_gram19_run : box5674_2_gram18_left.bind (run row5674Orientation.signs 19 0xa29772a9a29595a2a29772a992619031429091737163a06340317290a697a397769390634391) = box5674_2_gram19_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xa29772a9a29595a2a29772a992619031429091737163a06340317290a697a397769390634391 box5674_2_gram19_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xa29772a9a29595a2a29772a992619031429091737163 box5674_2_gram19_run8_eq (box5674_2_gram19_run16_eq))

private def box5674_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram19_run16 0 0 7 9 (-133967693008528) false).map Grid.toRows)
private def box5674_2_gram19_left : Option (Grid 12) := box5674_2_gram19_leftRows.map Grid.ofRows
private theorem box5674_2_gram19_left_eq : splitChild? row5674Orientation.signs box5674_2_gram19_run16 0 0 7 9 (-133967693008528) false = box5674_2_gram19_left := by decide +kernel

private def box5674_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram19_run16 0 0 7 9 (-133967693008528) true).map Grid.toRows)
private def box5674_2_gram19_right : Option (Grid 12) := box5674_2_gram19_rightRows.map Grid.ofRows
private theorem box5674_2_gram19_right_eq : splitChild? row5674Orientation.signs box5674_2_gram19_run16 0 0 7 9 (-133967693008528) true = box5674_2_gram19_right := by decide +kernel

private def box5674_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram19_left.bind (run row5674Orientation.signs 8 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173719290729261824172a9917395a27490))).map Grid.toRows)
private def box5674_2_gram20_run0 : Option (Grid 12) := box5674_2_gram20_run0Rows.map Grid.ofRows
private theorem box5674_2_gram20_run0_eq : (box5674_2_gram19_left.bind (run row5674Orientation.signs 8 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173719290729261824172a9917395a27490)) = box5674_2_gram20_run0 := by decide +kernel

private def box5674_2_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram20_run0.bind (run row5674Orientation.signs 8 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173))).map Grid.toRows)
private def box5674_2_gram20_run8 : Option (Grid 12) := box5674_2_gram20_run8Rows.map Grid.ofRows
private theorem box5674_2_gram20_run8_eq : (box5674_2_gram20_run0.bind (run row5674Orientation.signs 8 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173)) = box5674_2_gram20_run8 := by decide +kernel

private def box5674_2_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram20_run8.bind (run row5674Orientation.signs 8 0x21b6b184b24343928192b432429192613261))).map Grid.toRows)
private def box5674_2_gram20_run16 : Option (Grid 12) := box5674_2_gram20_run16Rows.map Grid.ofRows
private theorem box5674_2_gram20_run16_eq : (box5674_2_gram20_run8.bind (run row5674Orientation.signs 8 0x21b6b184b24343928192b432429192613261)) = box5674_2_gram20_run16 := by decide +kernel

private def box5674_2_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram20_run16.bind (run row5674Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5674_2_gram20_run24 : Option (Grid 12) := box5674_2_gram20_run24Rows.map Grid.ofRows
private theorem box5674_2_gram20_run24_eq : (box5674_2_gram20_run16.bind (run row5674Orientation.signs 1 0x21b6)) = box5674_2_gram20_run24 := by decide +kernel

private theorem box5674_2_gram20_run : box5674_2_gram19_left.bind (run row5674Orientation.signs 25 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173719290729261824172a9917395a27490) = box5674_2_gram20_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173719290729261824172a9917395a27490 box5674_2_gram20_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173 box5674_2_gram20_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x21b6b184b24343928192b432429192613261 box5674_2_gram20_run16_eq (box5674_2_gram20_run24_eq)))

def box5674_2_gram20 : Tree 12 := .close 25 0x21b6b184b24343928192b432429192613261219098704270423072a9a29540939173719290729261824172a9917395a27490
private theorem box5674_2_gram20_checked : box5674_2_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram20_run (by decide +kernel)

private def box5674_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram19_right.bind (run row5674Orientation.signs 8 0x72a5a29595a27590a297a29595a250a2a092729072a9a297a097a295907395a27290))).map Grid.toRows)
private def box5674_2_gram21_run0 : Option (Grid 12) := box5674_2_gram21_run0Rows.map Grid.ofRows
private theorem box5674_2_gram21_run0_eq : (box5674_2_gram19_right.bind (run row5674Orientation.signs 8 0x72a5a29595a27590a297a29595a250a2a092729072a9a297a097a295907395a27290)) = box5674_2_gram21_run0 := by decide +kernel

private def box5674_2_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram21_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a27590a297a29595a250a2a092))).map Grid.toRows)
private def box5674_2_gram21_run8 : Option (Grid 12) := box5674_2_gram21_run8Rows.map Grid.ofRows
private theorem box5674_2_gram21_run8_eq : (box5674_2_gram21_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a27590a297a29595a250a2a092)) = box5674_2_gram21_run8 := by decide +kernel

private def box5674_2_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram21_run8.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_2_gram21_run16 : Option (Grid 12) := box5674_2_gram21_run16Rows.map Grid.ofRows
private theorem box5674_2_gram21_run16_eq : (box5674_2_gram21_run8.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_2_gram21_run16 := by decide +kernel

private theorem box5674_2_gram21_run : box5674_2_gram19_right.bind (run row5674Orientation.signs 17 0x72a5a29595a27590a297a29595a250a2a092729072a9a297a097a295907395a27290) = box5674_2_gram21_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x72a5a29595a27590a297a29595a250a2a092729072a9a297a097a295907395a27290 box5674_2_gram21_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a29595a27590a297a29595a250a2a092 box5674_2_gram21_run8_eq (box5674_2_gram21_run16_eq))

def box5674_2_gram21 : Tree 12 := .close 17 0x72a5a29595a27590a297a29595a250a2a092729072a9a297a097a295907395a27290
private theorem box5674_2_gram21_checked : box5674_2_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram21_run (by decide +kernel)

def box5674_2_gram19 : Tree 12 := .split 19 0xa29772a9a29595a2a29772a992619031429091737163a06340317290a697a397769390634391 7 9 (-133967693008528) box5674_2_gram20 box5674_2_gram21
private theorem box5674_2_gram19_checked : box5674_2_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram19_run box5674_2_gram19_left_eq box5674_2_gram19_right_eq box5674_2_gram20_checked box5674_2_gram21_checked

private def box5674_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram18_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396b932b263a063a697a397b396769372939063b932))).map Grid.toRows)
private def box5674_2_gram22_run0 : Option (Grid 12) := box5674_2_gram22_run0Rows.map Grid.ofRows
private theorem box5674_2_gram22_run0_eq : (box5674_2_gram18_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396b932b263a063a697a397b396769372939063b932)) = box5674_2_gram22_run0 := by decide +kernel

private def box5674_2_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram22_run0.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396b932b263))).map Grid.toRows)
private def box5674_2_gram22_run8 : Option (Grid 12) := box5674_2_gram22_run8Rows.map Grid.ofRows
private theorem box5674_2_gram22_run8_eq : (box5674_2_gram22_run0.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396b932b263)) = box5674_2_gram22_run8 := by decide +kernel

private def box5674_2_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram22_run8.bind (run row5674Orientation.signs 2 0xb263b396))).map Grid.toRows)
private def box5674_2_gram22_run16 : Option (Grid 12) := box5674_2_gram22_run16Rows.map Grid.ofRows
private theorem box5674_2_gram22_run16_eq : (box5674_2_gram22_run8.bind (run row5674Orientation.signs 2 0xb263b396)) = box5674_2_gram22_run16 := by decide +kernel

private theorem box5674_2_gram22_run : box5674_2_gram18_right.bind (run row5674Orientation.signs 18 0xb263b396b932b263b396b932b263b396b932b263a063a697a397b396769372939063b932) = box5674_2_gram22_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb263b396b932b263b396b932b263b396b932b263a063a697a397b396769372939063b932 box5674_2_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb263b396b932b263b396b932b263b396b932b263 box5674_2_gram22_run8_eq (box5674_2_gram22_run16_eq))

private def box5674_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram22_run16 0 0 7 9 (-133967693008528) false).map Grid.toRows)
private def box5674_2_gram22_left : Option (Grid 12) := box5674_2_gram22_leftRows.map Grid.ofRows
private theorem box5674_2_gram22_left_eq : splitChild? row5674Orientation.signs box5674_2_gram22_run16 0 0 7 9 (-133967693008528) false = box5674_2_gram22_left := by decide +kernel

private def box5674_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram22_run16 0 0 7 9 (-133967693008528) true).map Grid.toRows)
private def box5674_2_gram22_right : Option (Grid 12) := box5674_2_gram22_rightRows.map Grid.ofRows
private theorem box5674_2_gram22_right_eq : splitChild? row5674Orientation.signs box5674_2_gram22_run16 0 0 7 9 (-133967693008528) true = box5674_2_gram22_right := by decide +kernel

private def box5674_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram22_left.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297a29595a272a9a29595a2a293a397a097))).map Grid.toRows)
private def box5674_2_gram23_run0 : Option (Grid 12) := box5674_2_gram23_run0Rows.map Grid.ofRows
private theorem box5674_2_gram23_run0_eq : (box5674_2_gram22_left.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297a29595a272a9a29595a2a293a397a097)) = box5674_2_gram23_run0 := by decide +kernel

private def box5674_2_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram23_run0.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297))).map Grid.toRows)
private def box5674_2_gram23_run8 : Option (Grid 12) := box5674_2_gram23_run8Rows.map Grid.ofRows
private theorem box5674_2_gram23_run8_eq : (box5674_2_gram23_run0.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297)) = box5674_2_gram23_run8 := by decide +kernel

private def box5674_2_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram23_run8.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b932))).map Grid.toRows)
private def box5674_2_gram23_run16 : Option (Grid 12) := box5674_2_gram23_run16Rows.map Grid.ofRows
private theorem box5674_2_gram23_run16_eq : (box5674_2_gram23_run8.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b932)) = box5674_2_gram23_run16 := by decide +kernel

private def box5674_2_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram23_run16.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba93))).map Grid.toRows)
private def box5674_2_gram23_run24 : Option (Grid 12) := box5674_2_gram23_run24Rows.map Grid.ofRows
private theorem box5674_2_gram23_run24_eq : (box5674_2_gram23_run16.bind (run row5674Orientation.signs 8 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba93)) = box5674_2_gram23_run24 := by decide +kernel

private def box5674_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram23_run24.bind (run row5674Orientation.signs 6 0x51a9a132a2b3a1b351b3b2a3))).map Grid.toRows)
private def box5674_2_gram23_run32 : Option (Grid 12) := box5674_2_gram23_run32Rows.map Grid.ofRows
private theorem box5674_2_gram23_run32_eq : (box5674_2_gram23_run24.bind (run row5674Orientation.signs 6 0x51a9a132a2b3a1b351b3b2a3)) = box5674_2_gram23_run32 := by decide +kernel

private theorem box5674_2_gram23_run : box5674_2_gram22_left.bind (run row5674Orientation.signs 38 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297a29595a272a9a29595a2a293a397a097) = box5674_2_gram23_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297a29595a272a9a29595a2a293a397a097 box5674_2_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 22 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297 box5674_2_gram23_run8_eq (run_from_eq row5674Orientation.signs 8 14 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b932 box5674_2_gram23_run16_eq (run_from_eq row5674Orientation.signs 8 6 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba93 box5674_2_gram23_run24_eq (box5674_2_gram23_run32_eq))))

private def box5674_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram23_run32 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5674_2_gram23_left : Option (Grid 12) := box5674_2_gram23_leftRows.map Grid.ofRows
private theorem box5674_2_gram23_left_eq : splitChild? row5674Orientation.signs box5674_2_gram23_run32 0 0 1 9 (38043311262737) false = box5674_2_gram23_left := by decide +kernel

private def box5674_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram23_run32 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5674_2_gram23_right : Option (Grid 12) := box5674_2_gram23_rightRows.map Grid.ofRows
private theorem box5674_2_gram23_right_eq : splitChild? row5674Orientation.signs box5674_2_gram23_run32 0 0 1 9 (38043311262737) true = box5674_2_gram23_right := by decide +kernel

private def box5674_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram23_left.bind (run row5674Orientation.signs 8 0x973272a932a9a29595a2a29192619521))).map Grid.toRows)
private def box5674_2_gram24_run0 : Option (Grid 12) := box5674_2_gram24_run0Rows.map Grid.ofRows
private theorem box5674_2_gram24_run0_eq : (box5674_2_gram23_left.bind (run row5674Orientation.signs 8 0x973272a932a9a29595a2a29192619521)) = box5674_2_gram24_run0 := by decide +kernel

private theorem box5674_2_gram24_run : box5674_2_gram23_left.bind (run row5674Orientation.signs 8 0x973272a932a9a29595a2a29192619521) = box5674_2_gram24_run0 :=
  box5674_2_gram24_run0_eq

def box5674_2_gram24 : Tree 12 := .close 8 0x973272a932a9a29595a2a29192619521
private theorem box5674_2_gram24_checked : box5674_2_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram24_run (by decide +kernel)

private def box5674_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram23_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52a13272a9a295b2a395a2ba52a2919261))).map Grid.toRows)
private def box5674_2_gram25_run0 : Option (Grid 12) := box5674_2_gram25_run0Rows.map Grid.ofRows
private theorem box5674_2_gram25_run0_eq : (box5674_2_gram23_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52a13272a9a295b2a395a2ba52a2919261)) = box5674_2_gram25_run0 := by decide +kernel

private def box5674_2_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram25_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52))).map Grid.toRows)
private def box5674_2_gram25_run8 : Option (Grid 12) := box5674_2_gram25_run8Rows.map Grid.ofRows
private theorem box5674_2_gram25_run8_eq : (box5674_2_gram25_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52)) = box5674_2_gram25_run8 := by decide +kernel

private def box5674_2_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram25_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a9))).map Grid.toRows)
private def box5674_2_gram25_run16 : Option (Grid 12) := box5674_2_gram25_run16Rows.map Grid.ofRows
private theorem box5674_2_gram25_run16_eq : (box5674_2_gram25_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a9)) = box5674_2_gram25_run16 := by decide +kernel

private def box5674_2_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram25_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130))).map Grid.toRows)
private def box5674_2_gram25_run24 : Option (Grid 12) := box5674_2_gram25_run24Rows.map Grid.ofRows
private theorem box5674_2_gram25_run24_eq : (box5674_2_gram25_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52a291926195212130)) = box5674_2_gram25_run24 := by decide +kernel

private theorem box5674_2_gram25_run : box5674_2_gram23_right.bind (run row5674Orientation.signs 32 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52a13272a9a295b2a395a2ba52a2919261) = box5674_2_gram25_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52a13272a9a295b2a395a2ba52a2919261 box5674_2_gram25_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52 box5674_2_gram25_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a9 box5674_2_gram25_run16_eq (box5674_2_gram25_run24_eq)))

def box5674_2_gram25 : Tree 12 := .close 32 0x92a5a2b3b2a3ba52a291926195212130321051a93297a2959521213072a951a93297a295a1b351b3b2a395a2b162ba52a13272a9a295b2a395a2ba52a2919261
private theorem box5674_2_gram25_checked : box5674_2_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram25_run (by decide +kernel)

def box5674_2_gram23 : Tree 12 := .split 38 0x51a9a132a2b3a1b351b3b2a3ba93b162b396b932a120a295b2a3ba9395a2b932a297b396a295b2a395a2b93272a9a297a295b2a3ba9395a272a9a297a29595a272a9a29595a2a293a397a097 1 9 (38043311262737) box5674_2_gram24 box5674_2_gram25
private theorem box5674_2_gram23_checked : box5674_2_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram23_run box5674_2_gram23_left_eq box5674_2_gram23_right_eq box5674_2_gram24_checked box5674_2_gram25_checked

private def box5674_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram22_right.bind (run row5674Orientation.signs 8 0xa29595a2a132a291a29595a2a297a17672a5a1b3a173a697a39776937293b1627190))).map Grid.toRows)
private def box5674_2_gram26_run0 : Option (Grid 12) := box5674_2_gram26_run0Rows.map Grid.ofRows
private theorem box5674_2_gram26_run0_eq : (box5674_2_gram22_right.bind (run row5674Orientation.signs 8 0xa29595a2a132a291a29595a2a297a17672a5a1b3a173a697a39776937293b1627190)) = box5674_2_gram26_run0 := by decide +kernel

private def box5674_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram26_run0.bind (run row5674Orientation.signs 8 0xa29595a2a132a291a29595a2a297a17672a5))).map Grid.toRows)
private def box5674_2_gram26_run8 : Option (Grid 12) := box5674_2_gram26_run8Rows.map Grid.ofRows
private theorem box5674_2_gram26_run8_eq : (box5674_2_gram26_run0.bind (run row5674Orientation.signs 8 0xa29595a2a132a291a29595a2a297a17672a5)) = box5674_2_gram26_run8 := by decide +kernel

private def box5674_2_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram26_run8.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_2_gram26_run16 : Option (Grid 12) := box5674_2_gram26_run16Rows.map Grid.ofRows
private theorem box5674_2_gram26_run16_eq : (box5674_2_gram26_run8.bind (run row5674Orientation.signs 1 0xa295)) = box5674_2_gram26_run16 := by decide +kernel

private theorem box5674_2_gram26_run : box5674_2_gram22_right.bind (run row5674Orientation.signs 17 0xa29595a2a132a291a29595a2a297a17672a5a1b3a173a697a39776937293b1627190) = box5674_2_gram26_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xa29595a2a132a291a29595a2a297a17672a5a1b3a173a697a39776937293b1627190 box5674_2_gram26_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xa29595a2a132a291a29595a2a297a17672a5 box5674_2_gram26_run8_eq (box5674_2_gram26_run16_eq))

private def box5674_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram26_run16 0 0 1 9 (38043311262737) false).map Grid.toRows)
private def box5674_2_gram26_left : Option (Grid 12) := box5674_2_gram26_leftRows.map Grid.ofRows
private theorem box5674_2_gram26_left_eq : splitChild? row5674Orientation.signs box5674_2_gram26_run16 0 0 1 9 (38043311262737) false = box5674_2_gram26_left := by decide +kernel

private def box5674_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram26_run16 0 0 1 9 (38043311262737) true).map Grid.toRows)
private def box5674_2_gram26_right : Option (Grid 12) := box5674_2_gram26_rightRows.map Grid.ofRows
private theorem box5674_2_gram26_right_eq : splitChild? row5674Orientation.signs box5674_2_gram26_run16 0 0 1 9 (38043311262737) true = box5674_2_gram26_right := by decide +kernel

private def box5674_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram26_left.bind (run row5674Orientation.signs 8 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176a295729395a2a132a691a29192617190))).map Grid.toRows)
private def box5674_2_gram27_run0 : Option (Grid 12) := box5674_2_gram27_run0Rows.map Grid.ofRows
private theorem box5674_2_gram27_run0_eq : (box5674_2_gram26_left.bind (run row5674Orientation.signs 8 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176a295729395a2a132a691a29192617190)) = box5674_2_gram27_run0 := by decide +kernel

private def box5674_2_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram27_run0.bind (run row5674Orientation.signs 8 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176))).map Grid.toRows)
private def box5674_2_gram27_run8 : Option (Grid 12) := box5674_2_gram27_run8Rows.map Grid.ofRows
private theorem box5674_2_gram27_run8_eq : (box5674_2_gram27_run0.bind (run row5674Orientation.signs 8 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176)) = box5674_2_gram27_run8 := by decide +kernel

private def box5674_2_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram27_run8.bind (run row5674Orientation.signs 8 0xa921a1902130a120921032103297a09772a5a2957293906395a2a0929072))).map Grid.toRows)
private def box5674_2_gram27_run16 : Option (Grid 12) := box5674_2_gram27_run16Rows.map Grid.ofRows
private theorem box5674_2_gram27_run16_eq : (box5674_2_gram27_run8.bind (run row5674Orientation.signs 8 0xa921a1902130a120921032103297a09772a5a2957293906395a2a0929072)) = box5674_2_gram27_run16 := by decide +kernel

private def box5674_2_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram27_run16.bind (run row5674Orientation.signs 7 0xa921a1902130a120921032103297))).map Grid.toRows)
private def box5674_2_gram27_run24 : Option (Grid 12) := box5674_2_gram27_run24Rows.map Grid.ofRows
private theorem box5674_2_gram27_run24_eq : (box5674_2_gram27_run16.bind (run row5674Orientation.signs 7 0xa921a1902130a120921032103297)) = box5674_2_gram27_run24 := by decide +kernel

private theorem box5674_2_gram27_run : box5674_2_gram26_left.bind (run row5674Orientation.signs 31 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176a295729395a2a132a691a29192617190) = box5674_2_gram27_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176a295729395a2a132a691a29192617190 box5674_2_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 15 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176 box5674_2_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 7 0xa921a1902130a120921032103297a09772a5a2957293906395a2a0929072 box5674_2_gram27_run16_eq (box5674_2_gram27_run24_eq)))

def box5674_2_gram27 : Tree 12 := .close 31 0xa921a1902130a120921032103297a09772a5a2957293906395a2a09290726032a29192617590213072a932a9a176a295729395a2a132a691a29192617190
private theorem box5674_2_gram27_checked : box5674_2_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram27_run (by decide +kernel)

private def box5674_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram26_right.bind (run row5674Orientation.signs 8 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a2919261))).map Grid.toRows)
private def box5674_2_gram28_run0 : Option (Grid 12) := box5674_2_gram28_run0Rows.map Grid.ofRows
private theorem box5674_2_gram28_run0_eq : (box5674_2_gram26_right.bind (run row5674Orientation.signs 8 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a2919261)) = box5674_2_gram28_run0 := by decide +kernel

private def box5674_2_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram28_run0.bind (run row5674Orientation.signs 8 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132))).map Grid.toRows)
private def box5674_2_gram28_run8 : Option (Grid 12) := box5674_2_gram28_run8Rows.map Grid.ofRows
private theorem box5674_2_gram28_run8_eq : (box5674_2_gram28_run0.bind (run row5674Orientation.signs 8 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132)) = box5674_2_gram28_run8 := by decide +kernel

private def box5674_2_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram28_run8.bind (run row5674Orientation.signs 8 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132))).map Grid.toRows)
private def box5674_2_gram28_run16 : Option (Grid 12) := box5674_2_gram28_run16Rows.map Grid.ofRows
private theorem box5674_2_gram28_run16_eq : (box5674_2_gram28_run8.bind (run row5674Orientation.signs 8 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132)) = box5674_2_gram28_run16 := by decide +kernel

private def box5674_2_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram28_run16.bind (run row5674Orientation.signs 6 0x95a2a29172a9a29595a2a132))).map Grid.toRows)
private def box5674_2_gram28_run24 : Option (Grid 12) := box5674_2_gram28_run24Rows.map Grid.ofRows
private theorem box5674_2_gram28_run24_eq : (box5674_2_gram28_run16.bind (run row5674Orientation.signs 6 0x95a2a29172a9a29595a2a132)) = box5674_2_gram28_run24 := by decide +kernel

private theorem box5674_2_gram28_run : box5674_2_gram26_right.bind (run row5674Orientation.signs 30 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a2919261) = box5674_2_gram28_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a2919261 box5674_2_gram28_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132 box5674_2_gram28_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132 box5674_2_gram28_run16_eq (box5674_2_gram28_run24_eq)))

private def box5674_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram28_run24 0 0 3 9 (-148987835812331) false).map Grid.toRows)
private def box5674_2_gram28_left : Option (Grid 12) := box5674_2_gram28_leftRows.map Grid.ofRows
private theorem box5674_2_gram28_left_eq : splitChild? row5674Orientation.signs box5674_2_gram28_run24 0 0 3 9 (-148987835812331) false = box5674_2_gram28_left := by decide +kernel

private def box5674_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram28_run24 0 0 3 9 (-148987835812331) true).map Grid.toRows)
private def box5674_2_gram28_right : Option (Grid 12) := box5674_2_gram28_rightRows.map Grid.ofRows
private theorem box5674_2_gram28_right_eq : splitChild? row5674Orientation.signs box5674_2_gram28_run24 0 0 3 9 (-148987835812331) true = box5674_2_gram28_right := by decide +kernel

private def box5674_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram28_left.bind (run row5674Orientation.signs 8 0x97329261213092a7329772a57293759090639031))).map Grid.toRows)
private def box5674_2_gram29_run0 : Option (Grid 12) := box5674_2_gram29_run0Rows.map Grid.ofRows
private theorem box5674_2_gram29_run0_eq : (box5674_2_gram28_left.bind (run row5674Orientation.signs 8 0x97329261213092a7329772a57293759090639031)) = box5674_2_gram29_run0 := by decide +kernel

private def box5674_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram29_run0.bind (run row5674Orientation.signs 2 0x97329261))).map Grid.toRows)
private def box5674_2_gram29_run8 : Option (Grid 12) := box5674_2_gram29_run8Rows.map Grid.ofRows
private theorem box5674_2_gram29_run8_eq : (box5674_2_gram29_run0.bind (run row5674Orientation.signs 2 0x97329261)) = box5674_2_gram29_run8 := by decide +kernel

private theorem box5674_2_gram29_run : box5674_2_gram28_left.bind (run row5674Orientation.signs 10 0x97329261213092a7329772a57293759090639031) = box5674_2_gram29_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x97329261213092a7329772a57293759090639031 box5674_2_gram29_run0_eq (box5674_2_gram29_run8_eq)

def box5674_2_gram29 : Tree 12 := .close 10 0x97329261213092a7329772a57293759090639031
private theorem box5674_2_gram29_checked : box5674_2_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram29_run (by decide +kernel)

private def box5674_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram28_right.bind (run row5674Orientation.signs 8 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397a297b3963296b2a3ba9372939063b932))).map Grid.toRows)
private def box5674_2_gram30_run0 : Option (Grid 12) := box5674_2_gram30_run0Rows.map Grid.ofRows
private theorem box5674_2_gram30_run0_eq : (box5674_2_gram28_right.bind (run row5674Orientation.signs 8 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397a297b3963296b2a3ba9372939063b932)) = box5674_2_gram30_run0 := by decide +kernel

private def box5674_2_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram30_run0.bind (run row5674Orientation.signs 8 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397))).map Grid.toRows)
private def box5674_2_gram30_run8 : Option (Grid 12) := box5674_2_gram30_run8Rows.map Grid.ofRows
private theorem box5674_2_gram30_run8_eq : (box5674_2_gram30_run0.bind (run row5674Orientation.signs 8 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397)) = box5674_2_gram30_run8 := by decide +kernel

private def box5674_2_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram30_run8.bind (run row5674Orientation.signs 8 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_2_gram30_run16 : Option (Grid 12) := box5674_2_gram30_run16Rows.map Grid.ofRows
private theorem box5674_2_gram30_run16_eq : (box5674_2_gram30_run8.bind (run row5674Orientation.signs 8 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93)) = box5674_2_gram30_run16 := by decide +kernel

private def box5674_2_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram30_run16.bind (run row5674Orientation.signs 5 0x92739372973292612130))).map Grid.toRows)
private def box5674_2_gram30_run24 : Option (Grid 12) := box5674_2_gram30_run24Rows.map Grid.ofRows
private theorem box5674_2_gram30_run24_eq : (box5674_2_gram30_run16.bind (run row5674Orientation.signs 5 0x92739372973292612130)) = box5674_2_gram30_run24 := by decide +kernel

private theorem box5674_2_gram30_run : box5674_2_gram28_right.bind (run row5674Orientation.signs 29 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397a297b3963296b2a3ba9372939063b932) = box5674_2_gram30_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397a297b3963296b2a3ba9372939063b932 box5674_2_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397 box5674_2_gram30_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93 box5674_2_gram30_run16_eq (box5674_2_gram30_run24_eq)))

def box5674_2_gram30 : Tree 12 := .close 29 0x92739372973292612130321092a7329772a5a295a2b3b2a3ba93a293729395a2b932926175902130a397a297b3963296b2a3ba9372939063b932
private theorem box5674_2_gram30_checked : box5674_2_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram30_run (by decide +kernel)

def box5674_2_gram28 : Tree 12 := .split 30 0x95a2a29172a9a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a2919261 3 9 (-148987835812331) box5674_2_gram29 box5674_2_gram30
private theorem box5674_2_gram28_checked : box5674_2_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram28_run box5674_2_gram28_left_eq box5674_2_gram28_right_eq box5674_2_gram29_checked box5674_2_gram30_checked

def box5674_2_gram26 : Tree 12 := .split 17 0xa29595a2a132a291a29595a2a297a17672a5a1b3a173a697a39776937293b1627190 1 9 (38043311262737) box5674_2_gram27 box5674_2_gram28
private theorem box5674_2_gram26_checked : box5674_2_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram26_run box5674_2_gram26_left_eq box5674_2_gram26_right_eq box5674_2_gram27_checked box5674_2_gram28_checked

def box5674_2_gram22 : Tree 12 := .split 18 0xb263b396b932b263b396b932b263b396b932b263a063a697a397b396769372939063b932 7 9 (-133967693008528) box5674_2_gram23 box5674_2_gram26
private theorem box5674_2_gram22_checked : box5674_2_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram22_run box5674_2_gram22_left_eq box5674_2_gram22_right_eq box5674_2_gram23_checked box5674_2_gram26_checked

def box5674_2_gram18 : Tree 12 := .split 1 0x9261 3 9 (-167623954161325) box5674_2_gram19 box5674_2_gram22
private theorem box5674_2_gram18_checked : box5674_2_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram18_run box5674_2_gram18_left_eq box5674_2_gram18_right_eq box5674_2_gram19_checked box5674_2_gram22_checked

private def box5674_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram17_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_2_gram31_run0 : Option (Grid 12) := box5674_2_gram31_run0Rows.map Grid.ofRows
private theorem box5674_2_gram31_run0_eq : (box5674_2_gram17_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_2_gram31_run0 := by decide +kernel

private theorem box5674_2_gram31_run : box5674_2_gram17_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_2_gram31_run0 :=
  box5674_2_gram31_run0_eq

private def box5674_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram31_run0 0 0 3 9 (-159323973393902) false).map Grid.toRows)
private def box5674_2_gram31_left : Option (Grid 12) := box5674_2_gram31_leftRows.map Grid.ofRows
private theorem box5674_2_gram31_left_eq : splitChild? row5674Orientation.signs box5674_2_gram31_run0 0 0 3 9 (-159323973393902) false = box5674_2_gram31_left := by decide +kernel

private def box5674_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram31_run0 0 0 3 9 (-159323973393902) true).map Grid.toRows)
private def box5674_2_gram31_right : Option (Grid 12) := box5674_2_gram31_rightRows.map Grid.ofRows
private theorem box5674_2_gram31_right_eq : splitChild? row5674Orientation.signs box5674_2_gram31_run0 0 0 3 9 (-159323973393902) true = box5674_2_gram31_right := by decide +kernel

private def box5674_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram31_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_2_gram32_run0 : Option (Grid 12) := box5674_2_gram32_run0Rows.map Grid.ofRows
private theorem box5674_2_gram32_run0_eq : (box5674_2_gram31_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_2_gram32_run0 := by decide +kernel

private theorem box5674_2_gram32_run : box5674_2_gram31_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_2_gram32_run0 :=
  box5674_2_gram32_run0_eq

def box5674_2_gram32 : Tree 12 := .close 1 0x9031
private theorem box5674_2_gram32_checked : box5674_2_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram32_run (by decide +kernel)

private def box5674_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram31_right.bind (run row5674Orientation.signs 8 0xb93280414091b396b29372939063b932))).map Grid.toRows)
private def box5674_2_gram33_run0 : Option (Grid 12) := box5674_2_gram33_run0Rows.map Grid.ofRows
private theorem box5674_2_gram33_run0_eq : (box5674_2_gram31_right.bind (run row5674Orientation.signs 8 0xb93280414091b396b29372939063b932)) = box5674_2_gram33_run0 := by decide +kernel

private theorem box5674_2_gram33_run : box5674_2_gram31_right.bind (run row5674Orientation.signs 8 0xb93280414091b396b29372939063b932) = box5674_2_gram33_run0 :=
  box5674_2_gram33_run0_eq

private def box5674_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram33_run0 0 0 7 9 (-133967693008528) false).map Grid.toRows)
private def box5674_2_gram33_left : Option (Grid 12) := box5674_2_gram33_leftRows.map Grid.ofRows
private theorem box5674_2_gram33_left_eq : splitChild? row5674Orientation.signs box5674_2_gram33_run0 0 0 7 9 (-133967693008528) false = box5674_2_gram33_left := by decide +kernel

private def box5674_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram33_run0 0 0 7 9 (-133967693008528) true).map Grid.toRows)
private def box5674_2_gram33_right : Option (Grid 12) := box5674_2_gram33_rightRows.map Grid.ofRows
private theorem box5674_2_gram33_right_eq : splitChild? row5674Orientation.signs box5674_2_gram33_run0 0 0 7 9 (-133967693008528) true = box5674_2_gram33_right := by decide +kernel

private def box5674_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram33_left.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3b2a3ba93a29395b8a397827676939870))).map Grid.toRows)
private def box5674_2_gram34_run0 : Option (Grid 12) := box5674_2_gram34_run0Rows.map Grid.ofRows
private theorem box5674_2_gram34_run0_eq : (box5674_2_gram33_left.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3b2a3ba93a29395b8a397827676939870)) = box5674_2_gram34_run0 := by decide +kernel

private def box5674_2_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram34_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3))).map Grid.toRows)
private def box5674_2_gram34_run8 : Option (Grid 12) := box5674_2_gram34_run8Rows.map Grid.ofRows
private theorem box5674_2_gram34_run8_eq : (box5674_2_gram34_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3)) = box5674_2_gram34_run8 := by decide +kernel

private def box5674_2_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram34_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396))).map Grid.toRows)
private def box5674_2_gram34_run16 : Option (Grid 12) := box5674_2_gram34_run16Rows.map Grid.ofRows
private theorem box5674_2_gram34_run16_eq : (box5674_2_gram34_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396)) = box5674_2_gram34_run16 := by decide +kernel

private def box5674_2_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram34_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396))).map Grid.toRows)
private def box5674_2_gram34_run24 : Option (Grid 12) := box5674_2_gram34_run24Rows.map Grid.ofRows
private theorem box5674_2_gram34_run24_eq : (box5674_2_gram34_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396)) = box5674_2_gram34_run24 := by decide +kernel

private def box5674_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram34_run24.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3))).map Grid.toRows)
private def box5674_2_gram34_run32 : Option (Grid 12) := box5674_2_gram34_run32Rows.map Grid.ofRows
private theorem box5674_2_gram34_run32_eq : (box5674_2_gram34_run24.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3)) = box5674_2_gram34_run32 := by decide +kernel

private def box5674_2_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram34_run32.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291))).map Grid.toRows)
private def box5674_2_gram34_run40 : Option (Grid 12) := box5674_2_gram34_run40Rows.map Grid.ofRows
private theorem box5674_2_gram34_run40_eq : (box5674_2_gram34_run32.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3b2a38192ba328291)) = box5674_2_gram34_run40 := by decide +kernel

private theorem box5674_2_gram34_run : box5674_2_gram33_left.bind (run row5674Orientation.signs 48 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3b2a3ba93a29395b8a397827676939870) = box5674_2_gram34_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3b2a3ba93a29395b8a397827676939870 box5674_2_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 32 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3 box5674_2_gram34_run8_eq (run_from_eq row5674Orientation.signs 8 24 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396 box5674_2_gram34_run16_eq (run_from_eq row5674Orientation.signs 8 16 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396 box5674_2_gram34_run24_eq (run_from_eq row5674Orientation.signs 8 8 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3 box5674_2_gram34_run32_eq (box5674_2_gram34_run40_eq)))))

def box5674_2_gram34 : Tree 12 := .close 48 0x21b6b2a5b184a2b3b2a38192ba328291b430213032bab396b2a582a5a295a2b3b2a395a28192b062ba52b9328291b396a295a2b3b2a395a28192ba52b932b396a295a2b3b2a395a2ba52b932a295a2b3b2a3ba93a29395b8a397827676939870
private theorem box5674_2_gram34_checked : box5674_2_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram34_run (by decide +kernel)

private def box5674_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram33_right.bind (run row5674Orientation.signs 8 0x9870a29595a24290a1b3b2a3ba93a293a193a397827676937293b162))).map Grid.toRows)
private def box5674_2_gram35_run0 : Option (Grid 12) := box5674_2_gram35_run0Rows.map Grid.ofRows
private theorem box5674_2_gram35_run0_eq : (box5674_2_gram33_right.bind (run row5674Orientation.signs 8 0x9870a29595a24290a1b3b2a3ba93a293a193a397827676937293b162)) = box5674_2_gram35_run0 := by decide +kernel

private def box5674_2_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram35_run0.bind (run row5674Orientation.signs 6 0x9870a29595a24290a1b3b2a3))).map Grid.toRows)
private def box5674_2_gram35_run8 : Option (Grid 12) := box5674_2_gram35_run8Rows.map Grid.ofRows
private theorem box5674_2_gram35_run8_eq : (box5674_2_gram35_run0.bind (run row5674Orientation.signs 6 0x9870a29595a24290a1b3b2a3)) = box5674_2_gram35_run8 := by decide +kernel

private theorem box5674_2_gram35_run : box5674_2_gram33_right.bind (run row5674Orientation.signs 14 0x9870a29595a24290a1b3b2a3ba93a293a193a397827676937293b162) = box5674_2_gram35_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x9870a29595a24290a1b3b2a3ba93a293a193a397827676937293b162 box5674_2_gram35_run0_eq (box5674_2_gram35_run8_eq)

private def box5674_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram35_run8 0 0 1 9 (76826989452152) false).map Grid.toRows)
private def box5674_2_gram35_left : Option (Grid 12) := box5674_2_gram35_leftRows.map Grid.ofRows
private theorem box5674_2_gram35_left_eq : splitChild? row5674Orientation.signs box5674_2_gram35_run8 0 0 1 9 (76826989452152) false = box5674_2_gram35_left := by decide +kernel

private def box5674_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram35_run8 0 0 1 9 (76826989452152) true).map Grid.toRows)
private def box5674_2_gram35_right : Option (Grid 12) := box5674_2_gram35_rightRows.map Grid.ofRows
private theorem box5674_2_gram35_right_eq : splitChild? row5674Orientation.signs box5674_2_gram35_run8 0 0 1 9 (76826989452152) true = box5674_2_gram35_right := by decide +kernel

private def box5674_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram35_left.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a295804395a28192b0624391a291429140919031))).map Grid.toRows)
private def box5674_2_gram36_run0 : Option (Grid 12) := box5674_2_gram36_run0Rows.map Grid.ofRows
private theorem box5674_2_gram36_run0_eq : (box5674_2_gram35_left.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a295804395a28192b0624391a291429140919031)) = box5674_2_gram36_run0 := by decide +kernel

private def box5674_2_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram36_run0.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a2958043))).map Grid.toRows)
private def box5674_2_gram36_run8 : Option (Grid 12) := box5674_2_gram36_run8Rows.map Grid.ofRows
private theorem box5674_2_gram36_run8_eq : (box5674_2_gram36_run0.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a2958043)) = box5674_2_gram36_run8 := by decide +kernel

private def box5674_2_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram36_run8.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a2))).map Grid.toRows)
private def box5674_2_gram36_run16 : Option (Grid 12) := box5674_2_gram36_run16Rows.map Grid.ofRows
private theorem box5674_2_gram36_run16_eq : (box5674_2_gram36_run8.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a2)) = box5674_2_gram36_run16 := by decide +kernel

private def box5674_2_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram36_run16.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932))).map Grid.toRows)
private def box5674_2_gram36_run24 : Option (Grid 12) := box5674_2_gram36_run24Rows.map Grid.ofRows
private theorem box5674_2_gram36_run24_eq : (box5674_2_gram36_run16.bind (run row5674Orientation.signs 8 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932)) = box5674_2_gram36_run24 := by decide +kernel

private def box5674_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram36_run24.bind (run row5674Orientation.signs 7 0xb1848192b162b4324291b261b231))).map Grid.toRows)
private def box5674_2_gram36_run32 : Option (Grid 12) := box5674_2_gram36_run32Rows.map Grid.ofRows
private theorem box5674_2_gram36_run32_eq : (box5674_2_gram36_run24.bind (run row5674Orientation.signs 7 0xb1848192b162b4324291b261b231)) = box5674_2_gram36_run32 := by decide +kernel

private theorem box5674_2_gram36_run : box5674_2_gram35_left.bind (run row5674Orientation.signs 39 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a295804395a28192b0624391a291429140919031) = box5674_2_gram36_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a295804395a28192b0624391a291429140919031 box5674_2_gram36_run0_eq (run_from_eq row5674Orientation.signs 8 23 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a2958043 box5674_2_gram36_run8_eq (run_from_eq row5674Orientation.signs 8 15 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a2 box5674_2_gram36_run16_eq (run_from_eq row5674Orientation.signs 8 7 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932 box5674_2_gram36_run24_eq (box5674_2_gram36_run32_eq))))

def box5674_2_gram36 : Tree 12 := .close 39 0xb1848192b162b4324291b261b23121303297b39672a5b1848192b162b932b432b291829175909870b396b18495a28192b432829180419870b430a295804395a28192b0624391a291429140919031
private theorem box5674_2_gram36_checked : box5674_2_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram36_run (by decide +kernel)

private def box5674_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram35_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_2_gram37_run0 : Option (Grid 12) := box5674_2_gram37_run0Rows.map Grid.ofRows
private theorem box5674_2_gram37_run0_eq : (box5674_2_gram35_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_2_gram37_run0 := by decide +kernel

private theorem box5674_2_gram37_run : box5674_2_gram35_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_2_gram37_run0 :=
  box5674_2_gram37_run0_eq

def box5674_2_gram37 : Tree 12 := .close 1 0x9031
private theorem box5674_2_gram37_checked : box5674_2_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram37_run (by decide +kernel)

def box5674_2_gram35 : Tree 12 := .split 14 0x9870a29595a24290a1b3b2a3ba93a293a193a397827676937293b162 1 9 (76826989452152) box5674_2_gram36 box5674_2_gram37
private theorem box5674_2_gram35_checked : box5674_2_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram35_run box5674_2_gram35_left_eq box5674_2_gram35_right_eq box5674_2_gram36_checked box5674_2_gram37_checked

def box5674_2_gram33 : Tree 12 := .split 8 0xb93280414091b396b29372939063b932 7 9 (-133967693008528) box5674_2_gram34 box5674_2_gram35
private theorem box5674_2_gram33_checked : box5674_2_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram33_run box5674_2_gram33_left_eq box5674_2_gram33_right_eq box5674_2_gram34_checked box5674_2_gram35_checked

def box5674_2_gram31 : Tree 12 := .split 1 0x4391 3 9 (-159323973393902) box5674_2_gram32 box5674_2_gram33
private theorem box5674_2_gram31_checked : box5674_2_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram31_run box5674_2_gram31_left_eq box5674_2_gram31_right_eq box5674_2_gram32_checked box5674_2_gram33_checked

def box5674_2_gram17 : Tree 12 := .split 0 0x0 1 9 (60333092601589) box5674_2_gram18 box5674_2_gram31
private theorem box5674_2_gram17_checked : box5674_2_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram17_run box5674_2_gram17_left_eq box5674_2_gram17_right_eq box5674_2_gram18_checked box5674_2_gram31_checked

def box5674_2_gram3 : Tree 12 := .split 0 0x0 7 9 (-157610525625456) box5674_2_gram4 box5674_2_gram17
private theorem box5674_2_gram3_checked : box5674_2_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram3_run box5674_2_gram3_left_eq box5674_2_gram3_right_eq box5674_2_gram4_checked box5674_2_gram17_checked

private def box5674_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram2_right.bind (run row5674Orientation.signs 8 0xb93293213210a295b2932130321095b6b932913260329321213032102130321021303296))).map Grid.toRows)
private def box5674_2_gram38_run0 : Option (Grid 12) := box5674_2_gram38_run0Rows.map Grid.ofRows
private theorem box5674_2_gram38_run0_eq : (box5674_2_gram2_right.bind (run row5674Orientation.signs 8 0xb93293213210a295b2932130321095b6b932913260329321213032102130321021303296)) = box5674_2_gram38_run0 := by decide +kernel

private def box5674_2_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram38_run0.bind (run row5674Orientation.signs 8 0xb93293213210a295b2932130321095b6b9329132))).map Grid.toRows)
private def box5674_2_gram38_run8 : Option (Grid 12) := box5674_2_gram38_run8Rows.map Grid.ofRows
private theorem box5674_2_gram38_run8_eq : (box5674_2_gram38_run0.bind (run row5674Orientation.signs 8 0xb93293213210a295b2932130321095b6b9329132)) = box5674_2_gram38_run8 := by decide +kernel

private def box5674_2_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram38_run8.bind (run row5674Orientation.signs 2 0xb9329321))).map Grid.toRows)
private def box5674_2_gram38_run16 : Option (Grid 12) := box5674_2_gram38_run16Rows.map Grid.ofRows
private theorem box5674_2_gram38_run16_eq : (box5674_2_gram38_run8.bind (run row5674Orientation.signs 2 0xb9329321)) = box5674_2_gram38_run16 := by decide +kernel

private theorem box5674_2_gram38_run : box5674_2_gram2_right.bind (run row5674Orientation.signs 18 0xb93293213210a295b2932130321095b6b932913260329321213032102130321021303296) = box5674_2_gram38_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xb93293213210a295b2932130321095b6b932913260329321213032102130321021303296 box5674_2_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xb93293213210a295b2932130321095b6b9329132 box5674_2_gram38_run8_eq (box5674_2_gram38_run16_eq))

private def box5674_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram38_run16 0 0 7 9 (-157610525625456) false).map Grid.toRows)
private def box5674_2_gram38_left : Option (Grid 12) := box5674_2_gram38_leftRows.map Grid.ofRows
private theorem box5674_2_gram38_left_eq : splitChild? row5674Orientation.signs box5674_2_gram38_run16 0 0 7 9 (-157610525625456) false = box5674_2_gram38_left := by decide +kernel

private def box5674_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram38_run16 0 0 7 9 (-157610525625456) true).map Grid.toRows)
private def box5674_2_gram38_right : Option (Grid 12) := box5674_2_gram38_rightRows.map Grid.ofRows
private theorem box5674_2_gram38_right_eq : splitChild? row5674Orientation.signs box5674_2_gram38_run16 0 0 7 9 (-157610525625456) true = box5674_2_gram38_right := by decide +kernel

private def box5674_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram38_left.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693))).map Grid.toRows)
private def box5674_2_gram39_run0 : Option (Grid 12) := box5674_2_gram39_run0Rows.map Grid.ofRows
private theorem box5674_2_gram39_run0_eq : (box5674_2_gram38_left.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693)) = box5674_2_gram39_run0 := by decide +kernel

private def box5674_2_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram39_run0.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_2_gram39_run8 : Option (Grid 12) := box5674_2_gram39_run8Rows.map Grid.ofRows
private theorem box5674_2_gram39_run8_eq : (box5674_2_gram39_run0.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93)) = box5674_2_gram39_run8 := by decide +kernel

private def box5674_2_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram39_run8.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b2))).map Grid.toRows)
private def box5674_2_gram39_run16 : Option (Grid 12) := box5674_2_gram39_run16Rows.map Grid.ofRows
private theorem box5674_2_gram39_run16_eq : (box5674_2_gram39_run8.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b2)) = box5674_2_gram39_run16 := by decide +kernel

private def box5674_2_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram39_run16.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b2))).map Grid.toRows)
private def box5674_2_gram39_run24 : Option (Grid 12) := box5674_2_gram39_run24Rows.map Grid.ofRows
private theorem box5674_2_gram39_run24_eq : (box5674_2_gram39_run16.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b2)) = box5674_2_gram39_run24 := by decide +kernel

private def box5674_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram39_run24.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162))).map Grid.toRows)
private def box5674_2_gram39_run32 : Option (Grid 12) := box5674_2_gram39_run32Rows.map Grid.ofRows
private theorem box5674_2_gram39_run32_eq : (box5674_2_gram39_run24.bind (run row5674Orientation.signs 8 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162)) = box5674_2_gram39_run32 := by decide +kernel

private def box5674_2_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram39_run32.bind (run row5674Orientation.signs 7 0xba3232b12130a3973296b2a592a5))).map Grid.toRows)
private def box5674_2_gram39_run40 : Option (Grid 12) := box5674_2_gram39_run40Rows.map Grid.ofRows
private theorem box5674_2_gram39_run40_eq : (box5674_2_gram39_run32.bind (run row5674Orientation.signs 7 0xba3232b12130a3973296b2a592a5)) = box5674_2_gram39_run40 := by decide +kernel

private theorem box5674_2_gram39_run : box5674_2_gram38_left.bind (run row5674Orientation.signs 47 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693) = box5674_2_gram39_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693 box5674_2_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 31 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93 box5674_2_gram39_run8_eq (run_from_eq row5674Orientation.signs 8 23 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b2 box5674_2_gram39_run16_eq (run_from_eq row5674Orientation.signs 8 15 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b2 box5674_2_gram39_run24_eq (run_from_eq row5674Orientation.signs 8 7 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162 box5674_2_gram39_run32_eq (box5674_2_gram39_run40_eq)))))

def box5674_2_gram39 : Tree 12 := .close 47 0xba3232b12130a3973296b2a592a5a295b184a2b3b2a3a3b295a2b3a2b162ba52b47093a7b796a295a2b3b2a3a3b295a2b062ba52b932a295a2b3b2a3a3b295a28192ba5282b5a295a2b3b2a3ba93a293403174a943a995b898a7a3977693
private theorem box5674_2_gram39_checked : box5674_2_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram39_run (by decide +kernel)

private def box5674_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram38_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_2_gram40_run0 : Option (Grid 12) := box5674_2_gram40_run0Rows.map Grid.ofRows
private theorem box5674_2_gram40_run0_eq : (box5674_2_gram38_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_2_gram40_run0 := by decide +kernel

private theorem box5674_2_gram40_run : box5674_2_gram38_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_2_gram40_run0 :=
  box5674_2_gram40_run0_eq

private def box5674_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram40_run0 0 0 1 9 (70390025248118) false).map Grid.toRows)
private def box5674_2_gram40_left : Option (Grid 12) := box5674_2_gram40_leftRows.map Grid.ofRows
private theorem box5674_2_gram40_left_eq : splitChild? row5674Orientation.signs box5674_2_gram40_run0 0 0 1 9 (70390025248118) false = box5674_2_gram40_left := by decide +kernel

private def box5674_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram40_run0 0 0 1 9 (70390025248118) true).map Grid.toRows)
private def box5674_2_gram40_right : Option (Grid 12) := box5674_2_gram40_rightRows.map Grid.ofRows
private theorem box5674_2_gram40_right_eq : splitChild? row5674Orientation.signs box5674_2_gram40_run0 0 0 1 9 (70390025248118) true = box5674_2_gram40_right := by decide +kernel

private def box5674_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram40_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b29332919321))).map Grid.toRows)
private def box5674_2_gram41_run0 : Option (Grid 12) := box5674_2_gram41_run0Rows.map Grid.ofRows
private theorem box5674_2_gram41_run0_eq : (box5674_2_gram40_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b29332919321)) = box5674_2_gram41_run0 := by decide +kernel

private def box5674_2_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram41_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b932))).map Grid.toRows)
private def box5674_2_gram41_run8 : Option (Grid 12) := box5674_2_gram41_run8Rows.map Grid.ofRows
private theorem box5674_2_gram41_run8_eq : (box5674_2_gram41_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b932)) = box5674_2_gram41_run8 := by decide +kernel

private def box5674_2_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram41_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210))).map Grid.toRows)
private def box5674_2_gram41_run16 : Option (Grid 12) := box5674_2_gram41_run16Rows.map Grid.ofRows
private theorem box5674_2_gram41_run16_eq : (box5674_2_gram41_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210)) = box5674_2_gram41_run16 := by decide +kernel

private def box5674_2_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram41_run16.bind (run row5674Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5674_2_gram41_run24 : Option (Grid 12) := box5674_2_gram41_run24Rows.map Grid.ofRows
private theorem box5674_2_gram41_run24_eq : (box5674_2_gram41_run16.bind (run row5674Orientation.signs 1 0x3120)) = box5674_2_gram41_run24 := by decide +kernel

private theorem box5674_2_gram41_run : box5674_2_gram40_left.bind (run row5674Orientation.signs 25 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b29332919321) = box5674_2_gram41_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b29332919321 box5674_2_gram41_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b932 box5674_2_gram41_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210 box5674_2_gram41_run16_eq (box5674_2_gram41_run24_eq)))

def box5674_2_gram41 : Tree 12 := .close 25 0x312032bab2a5a2b3b2a3a3b2b3a2ba323210b396a295a2b3b2a3ba93a3b295a2b93293212130b396a2b3ba93b29332919321
private theorem box5674_2_gram41_checked : box5674_2_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram41_run (by decide +kernel)

private def box5674_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram40_right.bind (run row5674Orientation.signs 4 0x7490b06240919063))).map Grid.toRows)
private def box5674_2_gram42_run0 : Option (Grid 12) := box5674_2_gram42_run0Rows.map Grid.ofRows
private theorem box5674_2_gram42_run0_eq : (box5674_2_gram40_right.bind (run row5674Orientation.signs 4 0x7490b06240919063)) = box5674_2_gram42_run0 := by decide +kernel

private theorem box5674_2_gram42_run : box5674_2_gram40_right.bind (run row5674Orientation.signs 4 0x7490b06240919063) = box5674_2_gram42_run0 :=
  box5674_2_gram42_run0_eq

private def box5674_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram42_run0 0 0 3 9 (-100285089016884) false).map Grid.toRows)
private def box5674_2_gram42_left : Option (Grid 12) := box5674_2_gram42_leftRows.map Grid.ofRows
private theorem box5674_2_gram42_left_eq : splitChild? row5674Orientation.signs box5674_2_gram42_run0 0 0 3 9 (-100285089016884) false = box5674_2_gram42_left := by decide +kernel

private def box5674_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram42_run0 0 0 3 9 (-100285089016884) true).map Grid.toRows)
private def box5674_2_gram42_right : Option (Grid 12) := box5674_2_gram42_rightRows.map Grid.ofRows
private theorem box5674_2_gram42_right_eq : splitChild? row5674Orientation.signs box5674_2_gram42_run0 0 0 3 9 (-100285089016884) true = box5674_2_gram42_right := by decide +kernel

private def box5674_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram42_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b2a3b162b430b396ba93b932409190634391))).map Grid.toRows)
private def box5674_2_gram43_run0 : Option (Grid 12) := box5674_2_gram43_run0Rows.map Grid.ofRows
private theorem box5674_2_gram43_run0_eq : (box5674_2_gram42_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b2a3b162b430b396ba93b932409190634391)) = box5674_2_gram43_run0 := by decide +kernel

private def box5674_2_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram43_run0.bind (run row5674Orientation.signs 7 0x62b1b2612130321021b6b194b2a3))).map Grid.toRows)
private def box5674_2_gram43_run8 : Option (Grid 12) := box5674_2_gram43_run8Rows.map Grid.ofRows
private theorem box5674_2_gram43_run8_eq : (box5674_2_gram43_run0.bind (run row5674Orientation.signs 7 0x62b1b2612130321021b6b194b2a3)) = box5674_2_gram43_run8 := by decide +kernel

private theorem box5674_2_gram43_run : box5674_2_gram42_left.bind (run row5674Orientation.signs 15 0x62b1b2612130321021b6b194b2a3b162b430b396ba93b932409190634391) = box5674_2_gram43_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x62b1b2612130321021b6b194b2a3b162b430b396ba93b932409190634391 box5674_2_gram43_run0_eq (box5674_2_gram43_run8_eq)

def box5674_2_gram43 : Tree 12 := .close 15 0x62b1b2612130321021b6b194b2a3b162b430b396ba93b932409190634391
private theorem box5674_2_gram43_checked : box5674_2_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram43_run (by decide +kernel)

private def box5674_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram42_right.bind (run row5674Orientation.signs 8 0xb194b162b932b4702130b79632967693b932))).map Grid.toRows)
private def box5674_2_gram44_run0 : Option (Grid 12) := box5674_2_gram44_run0Rows.map Grid.ofRows
private theorem box5674_2_gram44_run0_eq : (box5674_2_gram42_right.bind (run row5674Orientation.signs 8 0xb194b162b932b4702130b79632967693b932)) = box5674_2_gram44_run0 := by decide +kernel

private def box5674_2_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram44_run0.bind (run row5674Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5674_2_gram44_run8 : Option (Grid 12) := box5674_2_gram44_run8Rows.map Grid.ofRows
private theorem box5674_2_gram44_run8_eq : (box5674_2_gram44_run0.bind (run row5674Orientation.signs 1 0xb194)) = box5674_2_gram44_run8 := by decide +kernel

private theorem box5674_2_gram44_run : box5674_2_gram42_right.bind (run row5674Orientation.signs 9 0xb194b162b932b4702130b79632967693b932) = box5674_2_gram44_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb194b162b932b4702130b79632967693b932 box5674_2_gram44_run0_eq (box5674_2_gram44_run8_eq)

def box5674_2_gram44 : Tree 12 := .close 9 0xb194b162b932b4702130b79632967693b932
private theorem box5674_2_gram44_checked : box5674_2_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram44_run (by decide +kernel)

def box5674_2_gram42 : Tree 12 := .split 4 0x7490b06240919063 3 9 (-100285089016884) box5674_2_gram43 box5674_2_gram44
private theorem box5674_2_gram42_checked : box5674_2_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram42_run box5674_2_gram42_left_eq box5674_2_gram42_right_eq box5674_2_gram43_checked box5674_2_gram44_checked

def box5674_2_gram40 : Tree 12 := .split 1 0xa397 1 9 (70390025248118) box5674_2_gram41 box5674_2_gram42
private theorem box5674_2_gram40_checked : box5674_2_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram40_run box5674_2_gram40_left_eq box5674_2_gram40_right_eq box5674_2_gram41_checked box5674_2_gram42_checked

def box5674_2_gram38 : Tree 12 := .split 18 0xb93293213210a295b2932130321095b6b932913260329321213032102130321021303296 7 9 (-157610525625456) box5674_2_gram39 box5674_2_gram40
private theorem box5674_2_gram38_checked : box5674_2_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram38_run box5674_2_gram38_left_eq box5674_2_gram38_right_eq box5674_2_gram39_checked box5674_2_gram40_checked

def box5674_2_gram2 : Tree 12 := .split 0 0x0 3 9 (-130351717463337) box5674_2_gram3 box5674_2_gram38
theorem box5674_2_gram2_checked : box5674_2_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram2_run box5674_2_gram2_left_eq box5674_2_gram2_right_eq box5674_2_gram3_checked box5674_2_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
