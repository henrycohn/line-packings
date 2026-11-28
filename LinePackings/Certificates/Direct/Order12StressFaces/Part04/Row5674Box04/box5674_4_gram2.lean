module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box04.Bounds

/-! # Gram checks for row 5674 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_4_gram2_run : box5674_4_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram1_left

private def box5674_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram1_left 0 0 3 9 (-129065248993155) false).map Grid.toRows)
private def box5674_4_gram2_left : Option (Grid 12) := box5674_4_gram2_leftRows.map Grid.ofRows
private theorem box5674_4_gram2_left_eq : splitChild? row5674Orientation.signs box5674_4_gram1_left 0 0 3 9 (-129065248993155) false = box5674_4_gram2_left := by decide +kernel

private def box5674_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram1_left 0 0 3 9 (-129065248993155) true).map Grid.toRows)
private def box5674_4_gram2_right : Option (Grid 12) := box5674_4_gram2_rightRows.map Grid.ofRows
private theorem box5674_4_gram2_right_eq : splitChild? row5674Orientation.signs box5674_4_gram1_left 0 0 3 9 (-129065248993155) true = box5674_4_gram2_right := by decide +kernel

private theorem box5674_4_gram3_run : box5674_4_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram2_left

private def box5674_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram2_left 0 0 7 9 (-158702531986861) false).map Grid.toRows)
private def box5674_4_gram3_left : Option (Grid 12) := box5674_4_gram3_leftRows.map Grid.ofRows
private theorem box5674_4_gram3_left_eq : splitChild? row5674Orientation.signs box5674_4_gram2_left 0 0 7 9 (-158702531986861) false = box5674_4_gram3_left := by decide +kernel

private def box5674_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram2_left 0 0 7 9 (-158702531986861) true).map Grid.toRows)
private def box5674_4_gram3_right : Option (Grid 12) := box5674_4_gram3_rightRows.map Grid.ofRows
private theorem box5674_4_gram3_right_eq : splitChild? row5674Orientation.signs box5674_4_gram2_left 0 0 7 9 (-158702531986861) true = box5674_4_gram3_right := by decide +kernel

private theorem box5674_4_gram4_run : box5674_4_gram3_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram3_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram3_left

private def box5674_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram3_left 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5674_4_gram4_left : Option (Grid 12) := box5674_4_gram4_leftRows.map Grid.ofRows
private theorem box5674_4_gram4_left_eq : splitChild? row5674Orientation.signs box5674_4_gram3_left 0 0 1 9 (61775531923395) false = box5674_4_gram4_left := by decide +kernel

private def box5674_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram3_left 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5674_4_gram4_right : Option (Grid 12) := box5674_4_gram4_rightRows.map Grid.ofRows
private theorem box5674_4_gram4_right_eq : splitChild? row5674Orientation.signs box5674_4_gram3_left 0 0 1 9 (61775531923395) true = box5674_4_gram4_right := by decide +kernel

private def box5674_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram4_left.bind (run row5674Orientation.signs 2 0x80414031))).map Grid.toRows)
private def box5674_4_gram5_run0 : Option (Grid 12) := box5674_4_gram5_run0Rows.map Grid.ofRows
private theorem box5674_4_gram5_run0_eq : (box5674_4_gram4_left.bind (run row5674Orientation.signs 2 0x80414031)) = box5674_4_gram5_run0 := by decide +kernel

private theorem box5674_4_gram5_run : box5674_4_gram4_left.bind (run row5674Orientation.signs 2 0x80414031) = box5674_4_gram5_run0 :=
  box5674_4_gram5_run0_eq

private def box5674_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram5_run0 0 0 3 9 (-167350155833166) false).map Grid.toRows)
private def box5674_4_gram5_left : Option (Grid 12) := box5674_4_gram5_leftRows.map Grid.ofRows
private theorem box5674_4_gram5_left_eq : splitChild? row5674Orientation.signs box5674_4_gram5_run0 0 0 3 9 (-167350155833166) false = box5674_4_gram5_left := by decide +kernel

private def box5674_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram5_run0 0 0 3 9 (-167350155833166) true).map Grid.toRows)
private def box5674_4_gram5_right : Option (Grid 12) := box5674_4_gram5_rightRows.map Grid.ofRows
private theorem box5674_4_gram5_right_eq : splitChild? row5674Orientation.signs box5674_4_gram5_run0 0 0 3 9 (-167350155833166) true = box5674_4_gram5_right := by decide +kernel

private def box5674_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram5_left.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_4_gram6_run0 : Option (Grid 12) := box5674_4_gram6_run0Rows.map Grid.ofRows
private theorem box5674_4_gram6_run0_eq : (box5674_4_gram5_left.bind (run row5674Orientation.signs 1 0x9063)) = box5674_4_gram6_run0 := by decide +kernel

private theorem box5674_4_gram6_run : box5674_4_gram5_left.bind (run row5674Orientation.signs 1 0x9063) = box5674_4_gram6_run0 :=
  box5674_4_gram6_run0_eq

private def box5674_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram6_run0 0 0 7 9 (-182168797330019) false).map Grid.toRows)
private def box5674_4_gram6_left : Option (Grid 12) := box5674_4_gram6_leftRows.map Grid.ofRows
private theorem box5674_4_gram6_left_eq : splitChild? row5674Orientation.signs box5674_4_gram6_run0 0 0 7 9 (-182168797330019) false = box5674_4_gram6_left := by decide +kernel

private def box5674_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram6_run0 0 0 7 9 (-182168797330019) true).map Grid.toRows)
private def box5674_4_gram6_right : Option (Grid 12) := box5674_4_gram6_rightRows.map Grid.ofRows
private theorem box5674_4_gram6_right_eq : splitChild? row5674Orientation.signs box5674_4_gram6_run0 0 0 7 9 (-182168797330019) true = box5674_4_gram6_right := by decide +kernel

private def box5674_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram6_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_4_gram7_run0 : Option (Grid 12) := box5674_4_gram7_run0Rows.map Grid.ofRows
private theorem box5674_4_gram7_run0_eq : (box5674_4_gram6_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_4_gram7_run0 := by decide +kernel

private theorem box5674_4_gram7_run : box5674_4_gram6_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_4_gram7_run0 :=
  box5674_4_gram7_run0_eq

def box5674_4_gram7 : Tree 12 := .close 1 0x9074
private theorem box5674_4_gram7_checked : box5674_4_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram7_run (by decide +kernel)

private def box5674_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram6_right.bind (run row5674Orientation.signs 1 0x74a9))).map Grid.toRows)
private def box5674_4_gram8_run0 : Option (Grid 12) := box5674_4_gram8_run0Rows.map Grid.ofRows
private theorem box5674_4_gram8_run0_eq : (box5674_4_gram6_right.bind (run row5674Orientation.signs 1 0x74a9)) = box5674_4_gram8_run0 := by decide +kernel

private theorem box5674_4_gram8_run : box5674_4_gram6_right.bind (run row5674Orientation.signs 1 0x74a9) = box5674_4_gram8_run0 :=
  box5674_4_gram8_run0_eq

private def box5674_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram8_run0 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5674_4_gram8_left : Option (Grid 12) := box5674_4_gram8_leftRows.map Grid.ofRows
private theorem box5674_4_gram8_left_eq : splitChild? row5674Orientation.signs box5674_4_gram8_run0 0 0 1 9 (39840235925652) false = box5674_4_gram8_left := by decide +kernel

private def box5674_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram8_run0 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5674_4_gram8_right : Option (Grid 12) := box5674_4_gram8_rightRows.map Grid.ofRows
private theorem box5674_4_gram8_right_eq : splitChild? row5674Orientation.signs box5674_4_gram8_run0 0 0 1 9 (39840235925652) true = box5674_4_gram8_right := by decide +kernel

private def box5674_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram8_left.bind (run row5674Orientation.signs 8 0x9043937290724031729072a9a295724395a24391429192619031))).map Grid.toRows)
private def box5674_4_gram9_run0 : Option (Grid 12) := box5674_4_gram9_run0Rows.map Grid.ofRows
private theorem box5674_4_gram9_run0_eq : (box5674_4_gram8_left.bind (run row5674Orientation.signs 8 0x9043937290724031729072a9a295724395a24391429192619031)) = box5674_4_gram9_run0 := by decide +kernel

private def box5674_4_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram9_run0.bind (run row5674Orientation.signs 5 0x90439372907240317290))).map Grid.toRows)
private def box5674_4_gram9_run8 : Option (Grid 12) := box5674_4_gram9_run8Rows.map Grid.ofRows
private theorem box5674_4_gram9_run8_eq : (box5674_4_gram9_run0.bind (run row5674Orientation.signs 5 0x90439372907240317290)) = box5674_4_gram9_run8 := by decide +kernel

private theorem box5674_4_gram9_run : box5674_4_gram8_left.bind (run row5674Orientation.signs 13 0x9043937290724031729072a9a295724395a24391429192619031) = box5674_4_gram9_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x9043937290724031729072a9a295724395a24391429192619031 box5674_4_gram9_run0_eq (box5674_4_gram9_run8_eq)

def box5674_4_gram9 : Tree 12 := .close 13 0x9043937290724031729072a9a295724395a24391429192619031
private theorem box5674_4_gram9_checked : box5674_4_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram9_run (by decide +kernel)

private def box5674_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram8_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram10_run0 : Option (Grid 12) := box5674_4_gram10_run0Rows.map Grid.ofRows
private theorem box5674_4_gram10_run0_eq : (box5674_4_gram8_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram10_run0 := by decide +kernel

private theorem box5674_4_gram10_run : box5674_4_gram8_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram10_run0 :=
  box5674_4_gram10_run0_eq

def box5674_4_gram10 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram10_checked : box5674_4_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram10_run (by decide +kernel)

def box5674_4_gram8 : Tree 12 := .split 1 0x74a9 1 9 (39840235925652) box5674_4_gram9 box5674_4_gram10
private theorem box5674_4_gram8_checked : box5674_4_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram8_run box5674_4_gram8_left_eq box5674_4_gram8_right_eq box5674_4_gram9_checked box5674_4_gram10_checked

def box5674_4_gram6 : Tree 12 := .split 1 0x9063 7 9 (-182168797330019) box5674_4_gram7 box5674_4_gram8
private theorem box5674_4_gram6_checked : box5674_4_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram6_run box5674_4_gram6_left_eq box5674_4_gram6_right_eq box5674_4_gram7_checked box5674_4_gram8_checked

private def box5674_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram5_right.bind (run row5674Orientation.signs 2 0x98709063))).map Grid.toRows)
private def box5674_4_gram11_run0 : Option (Grid 12) := box5674_4_gram11_run0Rows.map Grid.ofRows
private theorem box5674_4_gram11_run0_eq : (box5674_4_gram5_right.bind (run row5674Orientation.signs 2 0x98709063)) = box5674_4_gram11_run0 := by decide +kernel

private theorem box5674_4_gram11_run : box5674_4_gram5_right.bind (run row5674Orientation.signs 2 0x98709063) = box5674_4_gram11_run0 :=
  box5674_4_gram11_run0_eq

private def box5674_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram11_run0 0 0 7 9 (-182168797330019) false).map Grid.toRows)
private def box5674_4_gram11_left : Option (Grid 12) := box5674_4_gram11_leftRows.map Grid.ofRows
private theorem box5674_4_gram11_left_eq : splitChild? row5674Orientation.signs box5674_4_gram11_run0 0 0 7 9 (-182168797330019) false = box5674_4_gram11_left := by decide +kernel

private def box5674_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram11_run0 0 0 7 9 (-182168797330019) true).map Grid.toRows)
private def box5674_4_gram11_right : Option (Grid 12) := box5674_4_gram11_rightRows.map Grid.ofRows
private theorem box5674_4_gram11_right_eq : splitChild? row5674Orientation.signs box5674_4_gram11_run0 0 0 7 9 (-182168797330019) true = box5674_4_gram11_right := by decide +kernel

private def box5674_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram11_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_4_gram12_run0 : Option (Grid 12) := box5674_4_gram12_run0Rows.map Grid.ofRows
private theorem box5674_4_gram12_run0_eq : (box5674_4_gram11_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_4_gram12_run0 := by decide +kernel

private theorem box5674_4_gram12_run : box5674_4_gram11_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_4_gram12_run0 :=
  box5674_4_gram12_run0_eq

def box5674_4_gram12 : Tree 12 := .close 1 0x9074
private theorem box5674_4_gram12_checked : box5674_4_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram12_run (by decide +kernel)

private def box5674_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram11_right.bind (run row5674Orientation.signs 8 0xb396a29595b8a1b3b162b932b2a3ba93b263a397b396b932))).map Grid.toRows)
private def box5674_4_gram13_run0 : Option (Grid 12) := box5674_4_gram13_run0Rows.map Grid.ofRows
private theorem box5674_4_gram13_run0_eq : (box5674_4_gram11_right.bind (run row5674Orientation.signs 8 0xb396a29595b8a1b3b162b932b2a3ba93b263a397b396b932)) = box5674_4_gram13_run0 := by decide +kernel

private def box5674_4_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram13_run0.bind (run row5674Orientation.signs 4 0xb396a29595b8a1b3))).map Grid.toRows)
private def box5674_4_gram13_run8 : Option (Grid 12) := box5674_4_gram13_run8Rows.map Grid.ofRows
private theorem box5674_4_gram13_run8_eq : (box5674_4_gram13_run0.bind (run row5674Orientation.signs 4 0xb396a29595b8a1b3)) = box5674_4_gram13_run8 := by decide +kernel

private theorem box5674_4_gram13_run : box5674_4_gram11_right.bind (run row5674Orientation.signs 12 0xb396a29595b8a1b3b162b932b2a3ba93b263a397b396b932) = box5674_4_gram13_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xb396a29595b8a1b3b162b932b2a3ba93b263a397b396b932 box5674_4_gram13_run0_eq (box5674_4_gram13_run8_eq)

private def box5674_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram13_run8 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5674_4_gram13_left : Option (Grid 12) := box5674_4_gram13_leftRows.map Grid.ofRows
private theorem box5674_4_gram13_left_eq : splitChild? row5674Orientation.signs box5674_4_gram13_run8 0 0 1 9 (39840235925652) false = box5674_4_gram13_left := by decide +kernel

private def box5674_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram13_run8 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5674_4_gram13_right : Option (Grid 12) := box5674_4_gram13_rightRows.map Grid.ofRows
private theorem box5674_4_gram13_right_eq : splitChild? row5674Orientation.signs box5674_4_gram13_run8 0 0 1 9 (39840235925652) true = box5674_4_gram13_right := by decide +kernel

private def box5674_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram13_left.bind (run row5674Orientation.signs 4 0x937272a972939261))).map Grid.toRows)
private def box5674_4_gram14_run0 : Option (Grid 12) := box5674_4_gram14_run0Rows.map Grid.ofRows
private theorem box5674_4_gram14_run0_eq : (box5674_4_gram13_left.bind (run row5674Orientation.signs 4 0x937272a972939261)) = box5674_4_gram14_run0 := by decide +kernel

private theorem box5674_4_gram14_run : box5674_4_gram13_left.bind (run row5674Orientation.signs 4 0x937272a972939261) = box5674_4_gram14_run0 :=
  box5674_4_gram14_run0_eq

def box5674_4_gram14 : Tree 12 := .close 4 0x937272a972939261
private theorem box5674_4_gram14_checked : box5674_4_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram14_run (by decide +kernel)

private def box5674_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram13_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3b2a3ba93b162b932a132a291b2a3a193))).map Grid.toRows)
private def box5674_4_gram15_run0 : Option (Grid 12) := box5674_4_gram15_run0Rows.map Grid.ofRows
private theorem box5674_4_gram15_run0_eq : (box5674_4_gram13_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3b2a3ba93b162b932a132a291b2a3a193)) = box5674_4_gram15_run0 := by decide +kernel

private def box5674_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram15_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3))).map Grid.toRows)
private def box5674_4_gram15_run8 : Option (Grid 12) := box5674_4_gram15_run8Rows.map Grid.ofRows
private theorem box5674_4_gram15_run8_eq : (box5674_4_gram15_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3)) = box5674_4_gram15_run8 := by decide +kernel

private def box5674_4_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram15_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162))).map Grid.toRows)
private def box5674_4_gram15_run16 : Option (Grid 12) := box5674_4_gram15_run16Rows.map Grid.ofRows
private theorem box5674_4_gram15_run16_eq : (box5674_4_gram15_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162)) = box5674_4_gram15_run16 := by decide +kernel

private def box5674_4_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram15_run16.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3ba52952151a9))).map Grid.toRows)
private def box5674_4_gram15_run24 : Option (Grid 12) := box5674_4_gram15_run24Rows.map Grid.ofRows
private theorem box5674_4_gram15_run24_eq : (box5674_4_gram15_run16.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3ba52952151a9)) = box5674_4_gram15_run24 := by decide +kernel

private theorem box5674_4_gram15_run : box5674_4_gram13_right.bind (run row5674Orientation.signs 30 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3b2a3ba93b162b932a132a291b2a3a193) = box5674_4_gram15_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3b2a3ba93b162b932a132a291b2a3a193 box5674_4_gram15_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3 box5674_4_gram15_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162 box5674_4_gram15_run16_eq (box5674_4_gram15_run24_eq)))

def box5674_4_gram15 : Tree 12 := .close 30 0x92a5a2b3b2a3ba52952151a9b396a295a2b3a1b351b3b2a395a2b162ba52b932a132952151a9b396a2b351b3b2a3ba93b162b932a132a291b2a3a193
private theorem box5674_4_gram15_checked : box5674_4_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram15_run (by decide +kernel)

def box5674_4_gram13 : Tree 12 := .split 12 0xb396a29595b8a1b3b162b932b2a3ba93b263a397b396b932 1 9 (39840235925652) box5674_4_gram14 box5674_4_gram15
private theorem box5674_4_gram13_checked : box5674_4_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram13_run box5674_4_gram13_left_eq box5674_4_gram13_right_eq box5674_4_gram14_checked box5674_4_gram15_checked

def box5674_4_gram11 : Tree 12 := .split 2 0x98709063 7 9 (-182168797330019) box5674_4_gram12 box5674_4_gram13
private theorem box5674_4_gram11_checked : box5674_4_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram11_run box5674_4_gram11_left_eq box5674_4_gram11_right_eq box5674_4_gram12_checked box5674_4_gram13_checked

def box5674_4_gram5 : Tree 12 := .split 2 0x80414031 3 9 (-167350155833166) box5674_4_gram6 box5674_4_gram11
private theorem box5674_4_gram5_checked : box5674_4_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram5_run box5674_4_gram5_left_eq box5674_4_gram5_right_eq box5674_4_gram6_checked box5674_4_gram11_checked

private theorem box5674_4_gram16_run : box5674_4_gram4_right.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram4_right :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram4_right

private def box5674_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram4_right 0 0 3 9 (-158512719527784) false).map Grid.toRows)
private def box5674_4_gram16_left : Option (Grid 12) := box5674_4_gram16_leftRows.map Grid.ofRows
private theorem box5674_4_gram16_left_eq : splitChild? row5674Orientation.signs box5674_4_gram4_right 0 0 3 9 (-158512719527784) false = box5674_4_gram16_left := by decide +kernel

private def box5674_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram4_right 0 0 3 9 (-158512719527784) true).map Grid.toRows)
private def box5674_4_gram16_right : Option (Grid 12) := box5674_4_gram16_rightRows.map Grid.ofRows
private theorem box5674_4_gram16_right_eq : splitChild? row5674Orientation.signs box5674_4_gram4_right 0 0 3 9 (-158512719527784) true = box5674_4_gram16_right := by decide +kernel

private def box5674_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram16_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram17_run0 : Option (Grid 12) := box5674_4_gram17_run0Rows.map Grid.ofRows
private theorem box5674_4_gram17_run0_eq : (box5674_4_gram16_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram17_run0 := by decide +kernel

private theorem box5674_4_gram17_run : box5674_4_gram16_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram17_run0 :=
  box5674_4_gram17_run0_eq

def box5674_4_gram17 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram17_checked : box5674_4_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram17_run (by decide +kernel)

private def box5674_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram16_right.bind (run row5674Orientation.signs 8 0xa2b3b2a3a2b3ba93a293b932a397b396b293b932))).map Grid.toRows)
private def box5674_4_gram18_run0 : Option (Grid 12) := box5674_4_gram18_run0Rows.map Grid.ofRows
private theorem box5674_4_gram18_run0_eq : (box5674_4_gram16_right.bind (run row5674Orientation.signs 8 0xa2b3b2a3a2b3ba93a293b932a397b396b293b932)) = box5674_4_gram18_run0 := by decide +kernel

private def box5674_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram18_run0.bind (run row5674Orientation.signs 2 0xa2b3b2a3))).map Grid.toRows)
private def box5674_4_gram18_run8 : Option (Grid 12) := box5674_4_gram18_run8Rows.map Grid.ofRows
private theorem box5674_4_gram18_run8_eq : (box5674_4_gram18_run0.bind (run row5674Orientation.signs 2 0xa2b3b2a3)) = box5674_4_gram18_run8 := by decide +kernel

private theorem box5674_4_gram18_run : box5674_4_gram16_right.bind (run row5674Orientation.signs 10 0xa2b3b2a3a2b3ba93a293b932a397b396b293b932) = box5674_4_gram18_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa2b3b2a3a2b3ba93a293b932a397b396b293b932 box5674_4_gram18_run0_eq (box5674_4_gram18_run8_eq)

private def box5674_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram18_run8 0 0 7 9 (-182168797330019) false).map Grid.toRows)
private def box5674_4_gram18_left : Option (Grid 12) := box5674_4_gram18_leftRows.map Grid.ofRows
private theorem box5674_4_gram18_left_eq : splitChild? row5674Orientation.signs box5674_4_gram18_run8 0 0 7 9 (-182168797330019) false = box5674_4_gram18_left := by decide +kernel

private def box5674_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram18_run8 0 0 7 9 (-182168797330019) true).map Grid.toRows)
private def box5674_4_gram18_right : Option (Grid 12) := box5674_4_gram18_rightRows.map Grid.ofRows
private theorem box5674_4_gram18_right_eq : splitChild? row5674Orientation.signs box5674_4_gram18_run8 0 0 7 9 (-182168797330019) true = box5674_4_gram18_right := by decide +kernel

private def box5674_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram18_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_4_gram19_run0 : Option (Grid 12) := box5674_4_gram19_run0Rows.map Grid.ofRows
private theorem box5674_4_gram19_run0_eq : (box5674_4_gram18_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_4_gram19_run0 := by decide +kernel

private theorem box5674_4_gram19_run : box5674_4_gram18_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_4_gram19_run0 :=
  box5674_4_gram19_run0_eq

def box5674_4_gram19 : Tree 12 := .close 1 0x9074
private theorem box5674_4_gram19_checked : box5674_4_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram19_run (by decide +kernel)

private def box5674_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram18_right.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3b2a3ba93a397b396a295729395a2b932))).map Grid.toRows)
private def box5674_4_gram20_run0 : Option (Grid 12) := box5674_4_gram20_run0Rows.map Grid.ofRows
private theorem box5674_4_gram20_run0_eq : (box5674_4_gram18_right.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3b2a3ba93a397b396a295729395a2b932)) = box5674_4_gram20_run0 := by decide +kernel

private def box5674_4_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram20_run0.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3))).map Grid.toRows)
private def box5674_4_gram20_run8 : Option (Grid 12) := box5674_4_gram20_run8Rows.map Grid.ofRows
private theorem box5674_4_gram20_run8_eq : (box5674_4_gram20_run0.bind (run row5674Orientation.signs 8 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3)) = box5674_4_gram20_run8 := by decide +kernel

private def box5674_4_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram20_run8.bind (run row5674Orientation.signs 3 0x937272a992a5))).map Grid.toRows)
private def box5674_4_gram20_run16 : Option (Grid 12) := box5674_4_gram20_run16Rows.map Grid.ofRows
private theorem box5674_4_gram20_run16_eq : (box5674_4_gram20_run8.bind (run row5674Orientation.signs 3 0x937272a992a5)) = box5674_4_gram20_run16 := by decide +kernel

private theorem box5674_4_gram20_run : box5674_4_gram18_right.bind (run row5674Orientation.signs 19 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3b2a3ba93a397b396a295729395a2b932) = box5674_4_gram20_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3b2a3ba93a397b396a295729395a2b932 box5674_4_gram20_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3 box5674_4_gram20_run8_eq (box5674_4_gram20_run16_eq))

def box5674_4_gram20 : Tree 12 := .close 19 0x937272a992a5a295a2b3b2a3a3b295a2b3a2ba52a2b3b2a3ba93a397b396a295729395a2b932
private theorem box5674_4_gram20_checked : box5674_4_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram20_run (by decide +kernel)

def box5674_4_gram18 : Tree 12 := .split 10 0xa2b3b2a3a2b3ba93a293b932a397b396b293b932 7 9 (-182168797330019) box5674_4_gram19 box5674_4_gram20
private theorem box5674_4_gram18_checked : box5674_4_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram18_run box5674_4_gram18_left_eq box5674_4_gram18_right_eq box5674_4_gram19_checked box5674_4_gram20_checked

def box5674_4_gram16 : Tree 12 := .split 0 0x0 3 9 (-158512719527784) box5674_4_gram17 box5674_4_gram18
private theorem box5674_4_gram16_checked : box5674_4_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram16_run box5674_4_gram16_left_eq box5674_4_gram16_right_eq box5674_4_gram17_checked box5674_4_gram18_checked

def box5674_4_gram4 : Tree 12 := .split 0 0x0 1 9 (61775531923395) box5674_4_gram5 box5674_4_gram16
private theorem box5674_4_gram4_checked : box5674_4_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram4_run box5674_4_gram4_left_eq box5674_4_gram4_right_eq box5674_4_gram5_checked box5674_4_gram16_checked

private theorem box5674_4_gram21_run : box5674_4_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram3_right

private def box5674_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram3_right 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5674_4_gram21_left : Option (Grid 12) := box5674_4_gram21_leftRows.map Grid.ofRows
private theorem box5674_4_gram21_left_eq : splitChild? row5674Orientation.signs box5674_4_gram3_right 0 0 1 9 (61775531923395) false = box5674_4_gram21_left := by decide +kernel

private def box5674_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram3_right 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5674_4_gram21_right : Option (Grid 12) := box5674_4_gram21_rightRows.map Grid.ofRows
private theorem box5674_4_gram21_right_eq : splitChild? row5674Orientation.signs box5674_4_gram3_right 0 0 1 9 (61775531923395) true = box5674_4_gram21_right := by decide +kernel

private theorem box5674_4_gram22_run : box5674_4_gram21_left.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram21_left :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram21_left

private def box5674_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram21_left 0 0 3 9 (-167350155833166) false).map Grid.toRows)
private def box5674_4_gram22_left : Option (Grid 12) := box5674_4_gram22_leftRows.map Grid.ofRows
private theorem box5674_4_gram22_left_eq : splitChild? row5674Orientation.signs box5674_4_gram21_left 0 0 3 9 (-167350155833166) false = box5674_4_gram22_left := by decide +kernel

private def box5674_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram21_left 0 0 3 9 (-167350155833166) true).map Grid.toRows)
private def box5674_4_gram22_right : Option (Grid 12) := box5674_4_gram22_rightRows.map Grid.ofRows
private theorem box5674_4_gram22_right_eq : splitChild? row5674Orientation.signs box5674_4_gram21_left 0 0 3 9 (-167350155833166) true = box5674_4_gram22_right := by decide +kernel

private def box5674_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram22_left.bind (run row5674Orientation.signs 8 0x72909261903191737163a063a697a39776939063))).map Grid.toRows)
private def box5674_4_gram23_run0 : Option (Grid 12) := box5674_4_gram23_run0Rows.map Grid.ofRows
private theorem box5674_4_gram23_run0_eq : (box5674_4_gram22_left.bind (run row5674Orientation.signs 8 0x72909261903191737163a063a697a39776939063)) = box5674_4_gram23_run0 := by decide +kernel

private def box5674_4_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram23_run0.bind (run row5674Orientation.signs 2 0x72909261))).map Grid.toRows)
private def box5674_4_gram23_run8 : Option (Grid 12) := box5674_4_gram23_run8Rows.map Grid.ofRows
private theorem box5674_4_gram23_run8_eq : (box5674_4_gram23_run0.bind (run row5674Orientation.signs 2 0x72909261)) = box5674_4_gram23_run8 := by decide +kernel

private theorem box5674_4_gram23_run : box5674_4_gram22_left.bind (run row5674Orientation.signs 10 0x72909261903191737163a063a697a39776939063) = box5674_4_gram23_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x72909261903191737163a063a697a39776939063 box5674_4_gram23_run0_eq (box5674_4_gram23_run8_eq)

private def box5674_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram23_run8 0 0 7 9 (-135236266643703) false).map Grid.toRows)
private def box5674_4_gram23_left : Option (Grid 12) := box5674_4_gram23_leftRows.map Grid.ofRows
private theorem box5674_4_gram23_left_eq : splitChild? row5674Orientation.signs box5674_4_gram23_run8 0 0 7 9 (-135236266643703) false = box5674_4_gram23_left := by decide +kernel

private def box5674_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram23_run8 0 0 7 9 (-135236266643703) true).map Grid.toRows)
private def box5674_4_gram23_right : Option (Grid 12) := box5674_4_gram23_rightRows.map Grid.ofRows
private theorem box5674_4_gram23_right_eq : splitChild? row5674Orientation.signs box5674_4_gram23_run8 0 0 7 9 (-135236266643703) true = box5674_4_gram23_right := by decide +kernel

private def box5674_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram23_left.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297a29595a2a291a12072a9a0978276a176))).map Grid.toRows)
private def box5674_4_gram24_run0 : Option (Grid 12) := box5674_4_gram24_run0Rows.map Grid.ofRows
private theorem box5674_4_gram24_run0_eq : (box5674_4_gram23_left.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297a29595a2a291a12072a9a0978276a176)) = box5674_4_gram24_run0 := by decide +kernel

private def box5674_4_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram24_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297))).map Grid.toRows)
private def box5674_4_gram24_run8 : Option (Grid 12) := box5674_4_gram24_run8Rows.map Grid.ofRows
private theorem box5674_4_gram24_run8_eq : (box5674_4_gram24_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297)) = box5674_4_gram24_run8 := by decide +kernel

private def box5674_4_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram24_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192))).map Grid.toRows)
private def box5674_4_gram24_run16 : Option (Grid 12) := box5674_4_gram24_run16Rows.map Grid.ofRows
private theorem box5674_4_gram24_run16_eq : (box5674_4_gram24_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192)) = box5674_4_gram24_run16 := by decide +kernel

private def box5674_4_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram24_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a2))).map Grid.toRows)
private def box5674_4_gram24_run24 : Option (Grid 12) := box5674_4_gram24_run24Rows.map Grid.ofRows
private theorem box5674_4_gram24_run24_eq : (box5674_4_gram24_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a2)) = box5674_4_gram24_run24 := by decide +kernel

private def box5674_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram24_run24.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072))).map Grid.toRows)
private def box5674_4_gram24_run32 : Option (Grid 12) := box5674_4_gram24_run32Rows.map Grid.ofRows
private theorem box5674_4_gram24_run32_eq : (box5674_4_gram24_run24.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072)) = box5674_4_gram24_run32 := by decide +kernel

private def box5674_4_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram24_run32.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b432439182914291926132612190))).map Grid.toRows)
private def box5674_4_gram24_run40 : Option (Grid 12) := box5674_4_gram24_run40Rows.map Grid.ofRows
private theorem box5674_4_gram24_run40_eq : (box5674_4_gram24_run32.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b432439182914291926132612190)) = box5674_4_gram24_run40 := by decide +kernel

private def box5674_4_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram24_run40.bind (run row5674Orientation.signs 4 0x321021b6b184b243))).map Grid.toRows)
private def box5674_4_gram24_run48 : Option (Grid 12) := box5674_4_gram24_run48Rows.map Grid.ofRows
private theorem box5674_4_gram24_run48_eq : (box5674_4_gram24_run40.bind (run row5674Orientation.signs 4 0x321021b6b184b243)) = box5674_4_gram24_run48 := by decide +kernel

private theorem box5674_4_gram24_run : box5674_4_gram23_left.bind (run row5674Orientation.signs 52 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297a29595a2a291a12072a9a0978276a176) = box5674_4_gram24_run48 :=
  run_from_eq row5674Orientation.signs 8 44 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297a29595a2a291a12072a9a0978276a176 box5674_4_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 36 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297 box5674_4_gram24_run8_eq (run_from_eq row5674Orientation.signs 8 28 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192 box5674_4_gram24_run16_eq (run_from_eq row5674Orientation.signs 8 20 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a2 box5674_4_gram24_run24_eq (run_from_eq row5674Orientation.signs 8 12 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072 box5674_4_gram24_run32_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b184b2438192b432439182914291926132612190 box5674_4_gram24_run40_eq (box5674_4_gram24_run48_eq))))))

def box5674_4_gram24 : Tree 12 := .close 52 0x321021b6b184b2438192b43243918291429192613261219098704270423040939173804371929072926180417490429072a9a295917395a27192926172a9a297a295917395a27192403172a9a297a29595a2439172a9a297a29595a2a291a12072a9a0978276a176
private theorem box5674_4_gram24_checked : box5674_4_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram24_run (by decide +kernel)

private def box5674_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram23_right.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290))).map Grid.toRows)
private def box5674_4_gram25_run0 : Option (Grid 12) := box5674_4_gram25_run0Rows.map Grid.ofRows
private theorem box5674_4_gram25_run0_eq : (box5674_4_gram23_right.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290)) = box5674_4_gram25_run0 := by decide +kernel

private def box5674_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram25_run0.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290))).map Grid.toRows)
private def box5674_4_gram25_run8 : Option (Grid 12) := box5674_4_gram25_run8Rows.map Grid.ofRows
private theorem box5674_4_gram25_run8_eq : (box5674_4_gram25_run0.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290)) = box5674_4_gram25_run8 := by decide +kernel

private def box5674_4_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram25_run8.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2))).map Grid.toRows)
private def box5674_4_gram25_run16 : Option (Grid 12) := box5674_4_gram25_run16Rows.map Grid.ofRows
private theorem box5674_4_gram25_run16_eq : (box5674_4_gram25_run8.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2)) = box5674_4_gram25_run16 := by decide +kernel

private def box5674_4_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram25_run16.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a2))).map Grid.toRows)
private def box5674_4_gram25_run24 : Option (Grid 12) := box5674_4_gram25_run24Rows.map Grid.ofRows
private theorem box5674_4_gram25_run24_eq : (box5674_4_gram25_run16.bind (run row5674Orientation.signs 8 0x9732932192702130972032a772a5759095a2)) = box5674_4_gram25_run24 := by decide +kernel

private def box5674_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram25_run24.bind (run row5674Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5674_4_gram25_run32 : Option (Grid 12) := box5674_4_gram25_run32Rows.map Grid.ofRows
private theorem box5674_4_gram25_run32_eq : (box5674_4_gram25_run24.bind (run row5674Orientation.signs 1 0x9732)) = box5674_4_gram25_run32 := by decide +kernel

private theorem box5674_4_gram25_run : box5674_4_gram23_right.bind (run row5674Orientation.signs 33 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290) = box5674_4_gram25_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290 box5674_4_gram25_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290 box5674_4_gram25_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2 box5674_4_gram25_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x9732932192702130972032a772a5759095a2 box5674_4_gram25_run24_eq (box5674_4_gram25_run32_eq))))

def box5674_4_gram25 : Tree 12 := .close 33 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290
private theorem box5674_4_gram25_checked : box5674_4_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram25_run (by decide +kernel)

def box5674_4_gram23 : Tree 12 := .split 10 0x72909261903191737163a063a697a39776939063 7 9 (-135236266643703) box5674_4_gram24 box5674_4_gram25
private theorem box5674_4_gram23_checked : box5674_4_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram23_run box5674_4_gram23_left_eq box5674_4_gram23_right_eq box5674_4_gram24_checked box5674_4_gram25_checked

private def box5674_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram22_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b3968276769372939063b932))).map Grid.toRows)
private def box5674_4_gram26_run0 : Option (Grid 12) := box5674_4_gram26_run0Rows.map Grid.ofRows
private theorem box5674_4_gram26_run0_eq : (box5674_4_gram22_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b3968276769372939063b932)) = box5674_4_gram26_run0 := by decide +kernel

private def box5674_4_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram26_run0.bind (run row5674Orientation.signs 5 0xb263b396b932b263b396))).map Grid.toRows)
private def box5674_4_gram26_run8 : Option (Grid 12) := box5674_4_gram26_run8Rows.map Grid.ofRows
private theorem box5674_4_gram26_run8_eq : (box5674_4_gram26_run0.bind (run row5674Orientation.signs 5 0xb263b396b932b263b396)) = box5674_4_gram26_run8 := by decide +kernel

private theorem box5674_4_gram26_run : box5674_4_gram22_right.bind (run row5674Orientation.signs 13 0xb263b396b932b263b396b932b263b3968276769372939063b932) = box5674_4_gram26_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xb263b396b932b263b396b932b263b3968276769372939063b932 box5674_4_gram26_run0_eq (box5674_4_gram26_run8_eq)

private def box5674_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram26_run8 0 0 7 9 (-135236266643703) false).map Grid.toRows)
private def box5674_4_gram26_left : Option (Grid 12) := box5674_4_gram26_leftRows.map Grid.ofRows
private theorem box5674_4_gram26_left_eq : splitChild? row5674Orientation.signs box5674_4_gram26_run8 0 0 7 9 (-135236266643703) false = box5674_4_gram26_left := by decide +kernel

private def box5674_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram26_run8 0 0 7 9 (-135236266643703) true).map Grid.toRows)
private def box5674_4_gram26_right : Option (Grid 12) := box5674_4_gram26_rightRows.map Grid.ofRows
private theorem box5674_4_gram26_right_eq : splitChild? row5674Orientation.signs box5674_4_gram26_run8 0 0 7 9 (-135236266643703) true = box5674_4_gram26_right := by decide +kernel

private def box5674_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram26_left.bind (run row5674Orientation.signs 7 0xa1b3b162403143a9a397b396b932))).map Grid.toRows)
private def box5674_4_gram27_run0 : Option (Grid 12) := box5674_4_gram27_run0Rows.map Grid.ofRows
private theorem box5674_4_gram27_run0_eq : (box5674_4_gram26_left.bind (run row5674Orientation.signs 7 0xa1b3b162403143a9a397b396b932)) = box5674_4_gram27_run0 := by decide +kernel

private theorem box5674_4_gram27_run : box5674_4_gram26_left.bind (run row5674Orientation.signs 7 0xa1b3b162403143a9a397b396b932) = box5674_4_gram27_run0 :=
  box5674_4_gram27_run0_eq

private def box5674_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram27_run0 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5674_4_gram27_left : Option (Grid 12) := box5674_4_gram27_leftRows.map Grid.ofRows
private theorem box5674_4_gram27_left_eq : splitChild? row5674Orientation.signs box5674_4_gram27_run0 0 0 1 9 (39840235925652) false = box5674_4_gram27_left := by decide +kernel

private def box5674_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram27_run0 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5674_4_gram27_right : Option (Grid 12) := box5674_4_gram27_rightRows.map Grid.ofRows
private theorem box5674_4_gram27_right_eq : splitChild? row5674Orientation.signs box5674_4_gram27_run0 0 0 1 9 (39840235925652) true = box5674_4_gram27_right := by decide +kernel

private def box5674_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram27_left.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b43243219870427042302130321032978041803140314290219072a98194749143914291409192619870))).map Grid.toRows)
private def box5674_4_gram28_run0 : Option (Grid 12) := box5674_4_gram28_run0Rows.map Grid.ofRows
private theorem box5674_4_gram28_run0_eq : (box5674_4_gram27_left.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b43243219870427042302130321032978041803140314290219072a98194749143914291409192619870)) = box5674_4_gram28_run0 := by decide +kernel

private def box5674_4_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram28_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432432198704270423021303210329780418031403142902190))).map Grid.toRows)
private def box5674_4_gram28_run8 : Option (Grid 12) := box5674_4_gram28_run8Rows.map Grid.ofRows
private theorem box5674_4_gram28_run8_eq : (box5674_4_gram28_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432432198704270423021303210329780418031403142902190)) = box5674_4_gram28_run8 := by decide +kernel

private def box5674_4_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram28_run8.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b4324321987042704230))).map Grid.toRows)
private def box5674_4_gram28_run16 : Option (Grid 12) := box5674_4_gram28_run16Rows.map Grid.ofRows
private theorem box5674_4_gram28_run16_eq : (box5674_4_gram28_run8.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b4324321987042704230)) = box5674_4_gram28_run16 := by decide +kernel

private def box5674_4_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram28_run16.bind (run row5674Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5674_4_gram28_run24 : Option (Grid 12) := box5674_4_gram28_run24Rows.map Grid.ofRows
private theorem box5674_4_gram28_run24_eq : (box5674_4_gram28_run16.bind (run row5674Orientation.signs 1 0x21b6)) = box5674_4_gram28_run24 := by decide +kernel

private theorem box5674_4_gram28_run : box5674_4_gram27_left.bind (run row5674Orientation.signs 25 0x21b6b184b2438192b43243219870427042302130321032978041803140314290219072a98194749143914291409192619870) = box5674_4_gram28_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x21b6b184b2438192b43243219870427042302130321032978041803140314290219072a98194749143914291409192619870 box5674_4_gram28_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x21b6b184b2438192b432432198704270423021303210329780418031403142902190 box5674_4_gram28_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x21b6b184b2438192b4324321987042704230 box5674_4_gram28_run16_eq (box5674_4_gram28_run24_eq)))

def box5674_4_gram28 : Tree 12 := .close 25 0x21b6b184b2438192b43243219870427042302130321032978041803140314290219072a98194749143914291409192619870
private theorem box5674_4_gram28_checked : box5674_4_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram28_run (by decide +kernel)

private def box5674_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram27_right.bind (run row5674Orientation.signs 8 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29180414031a19343919261))).map Grid.toRows)
private def box5674_4_gram29_run0 : Option (Grid 12) := box5674_4_gram29_run0Rows.map Grid.ofRows
private theorem box5674_4_gram29_run0_eq : (box5674_4_gram27_right.bind (run row5674Orientation.signs 8 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29180414031a19343919261)) = box5674_4_gram29_run0 := by decide +kernel

private def box5674_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram29_run0.bind (run row5674Orientation.signs 8 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132))).map Grid.toRows)
private def box5674_4_gram29_run8 : Option (Grid 12) := box5674_4_gram29_run8Rows.map Grid.ofRows
private theorem box5674_4_gram29_run8_eq : (box5674_4_gram29_run0.bind (run row5674Orientation.signs 8 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132)) = box5674_4_gram29_run8 := by decide +kernel

private def box5674_4_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram29_run8.bind (run row5674Orientation.signs 8 0xa291a29595a2a132a291a29595a2a132a291a295))).map Grid.toRows)
private def box5674_4_gram29_run16 : Option (Grid 12) := box5674_4_gram29_run16Rows.map Grid.ofRows
private theorem box5674_4_gram29_run16_eq : (box5674_4_gram29_run8.bind (run row5674Orientation.signs 8 0xa291a29595a2a132a291a29595a2a132a291a295)) = box5674_4_gram29_run16 := by decide +kernel

private def box5674_4_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram29_run16.bind (run row5674Orientation.signs 2 0xa291a295))).map Grid.toRows)
private def box5674_4_gram29_run24 : Option (Grid 12) := box5674_4_gram29_run24Rows.map Grid.ofRows
private theorem box5674_4_gram29_run24_eq : (box5674_4_gram29_run16.bind (run row5674Orientation.signs 2 0xa291a295)) = box5674_4_gram29_run24 := by decide +kernel

private theorem box5674_4_gram29_run : box5674_4_gram27_right.bind (run row5674Orientation.signs 26 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29180414031a19343919261) = box5674_4_gram29_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29180414031a19343919261 box5674_4_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 10 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132 box5674_4_gram29_run8_eq (run_from_eq row5674Orientation.signs 8 2 0xa291a29595a2a132a291a29595a2a132a291a295 box5674_4_gram29_run16_eq (box5674_4_gram29_run24_eq)))

private def box5674_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram29_run24 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5674_4_gram29_left : Option (Grid 12) := box5674_4_gram29_leftRows.map Grid.ofRows
private theorem box5674_4_gram29_left_eq : splitChild? row5674Orientation.signs box5674_4_gram29_run24 0 0 3 9 (-148207702413161) false = box5674_4_gram29_left := by decide +kernel

private def box5674_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram29_run24 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5674_4_gram29_right : Option (Grid 12) := box5674_4_gram29_rightRows.map Grid.ofRows
private theorem box5674_4_gram29_right_eq : splitChild? row5674Orientation.signs box5674_4_gram29_run24 0 0 3 9 (-148207702413161) true = box5674_4_gram29_right := by decide +kernel

private def box5674_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram29_left.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3ba939063804381924391409190319870))).map Grid.toRows)
private def box5674_4_gram30_run0 : Option (Grid 12) := box5674_4_gram30_run0Rows.map Grid.ofRows
private theorem box5674_4_gram30_run0_eq : (box5674_4_gram29_left.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3ba939063804381924391409190319870)) = box5674_4_gram30_run0 := by decide +kernel

private def box5674_4_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram30_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3))).map Grid.toRows)
private def box5674_4_gram30_run8 : Option (Grid 12) := box5674_4_gram30_run8Rows.map Grid.ofRows
private theorem box5674_4_gram30_run8_eq : (box5674_4_gram30_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3)) = box5674_4_gram30_run8 := by decide +kernel

private def box5674_4_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram30_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b9326032))).map Grid.toRows)
private def box5674_4_gram30_run16 : Option (Grid 12) := box5674_4_gram30_run16Rows.map Grid.ofRows
private theorem box5674_4_gram30_run16_eq : (box5674_4_gram30_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b9326032)) = box5674_4_gram30_run16 := by decide +kernel

private def box5674_4_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram30_run16.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a38192829192613261))).map Grid.toRows)
private def box5674_4_gram30_run24 : Option (Grid 12) := box5674_4_gram30_run24Rows.map Grid.ofRows
private theorem box5674_4_gram30_run24_eq : (box5674_4_gram30_run16.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b2a38192829192613261)) = box5674_4_gram30_run24 := by decide +kernel

private def box5674_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram30_run24.bind (run row5674Orientation.signs 3 0x632121306120))).map Grid.toRows)
private def box5674_4_gram30_run32 : Option (Grid 12) := box5674_4_gram30_run32Rows.map Grid.ofRows
private theorem box5674_4_gram30_run32_eq : (box5674_4_gram30_run24.bind (run row5674Orientation.signs 3 0x632121306120)) = box5674_4_gram30_run32 := by decide +kernel

private theorem box5674_4_gram30_run : box5674_4_gram29_left.bind (run row5674Orientation.signs 35 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3ba939063804381924391409190319870) = box5674_4_gram30_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3ba939063804381924391409190319870 box5674_4_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3 box5674_4_gram30_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b9326032 box5674_4_gram30_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x632121306120321021b6b184b2a38192829192613261 box5674_4_gram30_run24_eq (box5674_4_gram30_run32_eq))))

def box5674_4_gram30 : Tree 12 := .close 35 0x632121306120321021b6b184b2a3819282919261326121909870b430b3968192b062b93260328291409192613261804121909870b2a3ba939063804381924391409190319870
private theorem box5674_4_gram30_checked : box5674_4_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram30_run (by decide +kernel)

private def box5674_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram29_right.bind (run row5674Orientation.signs 8 0x92a595212130321051a9a2b351b3b2a3ba93b162b932a13292612130a3973296b293))).map Grid.toRows)
private def box5674_4_gram31_run0 : Option (Grid 12) := box5674_4_gram31_run0Rows.map Grid.ofRows
private theorem box5674_4_gram31_run0_eq : (box5674_4_gram29_right.bind (run row5674Orientation.signs 8 0x92a595212130321051a9a2b351b3b2a3ba93b162b932a13292612130a3973296b293)) = box5674_4_gram31_run0 := by decide +kernel

private def box5674_4_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram31_run0.bind (run row5674Orientation.signs 8 0x92a595212130321051a9a2b351b3b2a3ba93))).map Grid.toRows)
private def box5674_4_gram31_run8 : Option (Grid 12) := box5674_4_gram31_run8Rows.map Grid.ofRows
private theorem box5674_4_gram31_run8_eq : (box5674_4_gram31_run0.bind (run row5674Orientation.signs 8 0x92a595212130321051a9a2b351b3b2a3ba93)) = box5674_4_gram31_run8 := by decide +kernel

private def box5674_4_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram31_run8.bind (run row5674Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5674_4_gram31_run16 : Option (Grid 12) := box5674_4_gram31_run16Rows.map Grid.ofRows
private theorem box5674_4_gram31_run16_eq : (box5674_4_gram31_run8.bind (run row5674Orientation.signs 1 0x92a5)) = box5674_4_gram31_run16 := by decide +kernel

private theorem box5674_4_gram31_run : box5674_4_gram29_right.bind (run row5674Orientation.signs 17 0x92a595212130321051a9a2b351b3b2a3ba93b162b932a13292612130a3973296b293) = box5674_4_gram31_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x92a595212130321051a9a2b351b3b2a3ba93b162b932a13292612130a3973296b293 box5674_4_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x92a595212130321051a9a2b351b3b2a3ba93 box5674_4_gram31_run8_eq (box5674_4_gram31_run16_eq))

def box5674_4_gram31 : Tree 12 := .close 17 0x92a595212130321051a9a2b351b3b2a3ba93b162b932a13292612130a3973296b293
private theorem box5674_4_gram31_checked : box5674_4_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram31_run (by decide +kernel)

def box5674_4_gram29 : Tree 12 := .split 26 0xa291a29595a2a132a291a29595a2a132a291a29595a2a132a291a29595a2a132a291a132a29595a2a29180414031a19343919261 3 9 (-148207702413161) box5674_4_gram30 box5674_4_gram31
private theorem box5674_4_gram29_checked : box5674_4_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram29_run box5674_4_gram29_left_eq box5674_4_gram29_right_eq box5674_4_gram30_checked box5674_4_gram31_checked

def box5674_4_gram27 : Tree 12 := .split 7 0xa1b3b162403143a9a397b396b932 1 9 (39840235925652) box5674_4_gram28 box5674_4_gram29
private theorem box5674_4_gram27_checked : box5674_4_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram27_run box5674_4_gram27_left_eq box5674_4_gram27_right_eq box5674_4_gram28_checked box5674_4_gram29_checked

private def box5674_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram26_right.bind (run row5674Orientation.signs 8 0xa1b3a1737163a063b162b062a697a3977693))).map Grid.toRows)
private def box5674_4_gram32_run0 : Option (Grid 12) := box5674_4_gram32_run0Rows.map Grid.ofRows
private theorem box5674_4_gram32_run0_eq : (box5674_4_gram26_right.bind (run row5674Orientation.signs 8 0xa1b3a1737163a063b162b062a697a3977693)) = box5674_4_gram32_run0 := by decide +kernel

private def box5674_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram32_run0.bind (run row5674Orientation.signs 1 0xa1b3))).map Grid.toRows)
private def box5674_4_gram32_run8 : Option (Grid 12) := box5674_4_gram32_run8Rows.map Grid.ofRows
private theorem box5674_4_gram32_run8_eq : (box5674_4_gram32_run0.bind (run row5674Orientation.signs 1 0xa1b3)) = box5674_4_gram32_run8 := by decide +kernel

private theorem box5674_4_gram32_run : box5674_4_gram26_right.bind (run row5674Orientation.signs 9 0xa1b3a1737163a063b162b062a697a3977693) = box5674_4_gram32_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa1b3a1737163a063b162b062a697a3977693 box5674_4_gram32_run0_eq (box5674_4_gram32_run8_eq)

private def box5674_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram32_run8 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5674_4_gram32_left : Option (Grid 12) := box5674_4_gram32_leftRows.map Grid.ofRows
private theorem box5674_4_gram32_left_eq : splitChild? row5674Orientation.signs box5674_4_gram32_run8 0 0 1 9 (39840235925652) false = box5674_4_gram32_left := by decide +kernel

private def box5674_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram32_run8 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5674_4_gram32_right : Option (Grid 12) := box5674_4_gram32_rightRows.map Grid.ofRows
private theorem box5674_4_gram32_right_eq : splitChild? row5674Orientation.signs box5674_4_gram32_run8 0 0 1 9 (39840235925652) true = box5674_4_gram32_right := by decide +kernel

private def box5674_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram32_left.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192a2919261219072a9a29595a2a2919261))).map Grid.toRows)
private def box5674_4_gram33_run0 : Option (Grid 12) := box5674_4_gram33_run0Rows.map Grid.ofRows
private theorem box5674_4_gram33_run0_eq : (box5674_4_gram32_left.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192a2919261219072a9a29595a2a2919261)) = box5674_4_gram33_run0 := by decide +kernel

private def box5674_4_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram33_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192))).map Grid.toRows)
private def box5674_4_gram33_run8 : Option (Grid 12) := box5674_4_gram33_run8Rows.map Grid.ofRows
private theorem box5674_4_gram33_run8_eq : (box5674_4_gram33_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192)) = box5674_4_gram33_run8 := by decide +kernel

private def box5674_4_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram33_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a2919261))).map Grid.toRows)
private def box5674_4_gram33_run16 : Option (Grid 12) := box5674_4_gram33_run16Rows.map Grid.ofRows
private theorem box5674_4_gram33_run16_eq : (box5674_4_gram33_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a2919261)) = box5674_4_gram33_run16 := by decide +kernel

private def box5674_4_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram33_run16.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a2))).map Grid.toRows)
private def box5674_4_gram33_run24 : Option (Grid 12) := box5674_4_gram33_run24Rows.map Grid.ofRows
private theorem box5674_4_gram33_run24_eq : (box5674_4_gram33_run16.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a29192617590213032103297a173906395a2)) = box5674_4_gram33_run24 := by decide +kernel

private def box5674_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram33_run24.bind (run row5674Orientation.signs 5 0x72a5a295729395a2a291))).map Grid.toRows)
private def box5674_4_gram33_run32 : Option (Grid 12) := box5674_4_gram33_run32Rows.map Grid.ofRows
private theorem box5674_4_gram33_run32_eq : (box5674_4_gram33_run24.bind (run row5674Orientation.signs 5 0x72a5a295729395a2a291)) = box5674_4_gram33_run32 := by decide +kernel

private theorem box5674_4_gram33_run : box5674_4_gram32_left.bind (run row5674Orientation.signs 37 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192a2919261219072a9a29595a2a2919261) = box5674_4_gram33_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192a2919261219072a9a29595a2a2919261 box5674_4_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192 box5674_4_gram33_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a2919261 box5674_4_gram33_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a295729395a2a29192617590213032103297a173906395a2 box5674_4_gram33_run24_eq (box5674_4_gram33_run32_eq))))

def box5674_4_gram33 : Tree 12 := .close 37 0x72a5a295729395a2a29192617590213032103297a173906395a250a27192a0929072a1326032a29192612130321072a93297a176a29595a27192a2919261219072a9a29595a2a2919261
private theorem box5674_4_gram33_checked : box5674_4_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram33_run (by decide +kernel)

private def box5674_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram32_right.bind (run row5674Orientation.signs 3 0x804140314391))).map Grid.toRows)
private def box5674_4_gram34_run0 : Option (Grid 12) := box5674_4_gram34_run0Rows.map Grid.ofRows
private theorem box5674_4_gram34_run0_eq : (box5674_4_gram32_right.bind (run row5674Orientation.signs 3 0x804140314391)) = box5674_4_gram34_run0 := by decide +kernel

private theorem box5674_4_gram34_run : box5674_4_gram32_right.bind (run row5674Orientation.signs 3 0x804140314391) = box5674_4_gram34_run0 :=
  box5674_4_gram34_run0_eq

private def box5674_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram34_run0 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5674_4_gram34_left : Option (Grid 12) := box5674_4_gram34_leftRows.map Grid.ofRows
private theorem box5674_4_gram34_left_eq : splitChild? row5674Orientation.signs box5674_4_gram34_run0 0 0 3 9 (-148207702413161) false = box5674_4_gram34_left := by decide +kernel

private def box5674_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram34_run0 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5674_4_gram34_right : Option (Grid 12) := box5674_4_gram34_rightRows.map Grid.ofRows
private theorem box5674_4_gram34_right_eq : splitChild? row5674Orientation.signs box5674_4_gram34_run0 0 0 3 9 (-148207702413161) true = box5674_4_gram34_right := by decide +kernel

private def box5674_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram34_left.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b396827676937293a19390638043439140919031))).map Grid.toRows)
private def box5674_4_gram35_run0 : Option (Grid 12) := box5674_4_gram35_run0Rows.map Grid.ofRows
private theorem box5674_4_gram35_run0_eq : (box5674_4_gram34_left.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b396827676937293a19390638043439140919031)) = box5674_4_gram35_run0 := by decide +kernel

private def box5674_4_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run0.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b3968276))).map Grid.toRows)
private def box5674_4_gram35_run8 : Option (Grid 12) := box5674_4_gram35_run8Rows.map Grid.ofRows
private theorem box5674_4_gram35_run8_eq : (box5674_4_gram35_run0.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b3968276)) = box5674_4_gram35_run8 := by decide +kernel

private def box5674_4_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run8.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a2918291429140919261326180414290))).map Grid.toRows)
private def box5674_4_gram35_run16 : Option (Grid 12) := box5674_4_gram35_run16Rows.map Grid.ofRows
private theorem box5674_4_gram35_run16_eq : (box5674_4_gram35_run8.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a2918291429140919261326180414290)) = box5674_4_gram35_run16 := by decide +kernel

private def box5674_4_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run16.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432))).map Grid.toRows)
private def box5674_4_gram35_run24 : Option (Grid 12) := box5674_4_gram35_run24Rows.map Grid.ofRows
private theorem box5674_4_gram35_run24_eq : (box5674_4_gram35_run16.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432)) = box5674_4_gram35_run24 := by decide +kernel

private def box5674_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run24.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210))).map Grid.toRows)
private def box5674_4_gram35_run32 : Option (Grid 12) := box5674_4_gram35_run32Rows.map Grid.ofRows
private theorem box5674_4_gram35_run32_eq : (box5674_4_gram35_run24.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210)) = box5674_4_gram35_run32 := by decide +kernel

private def box5674_4_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run32.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062))).map Grid.toRows)
private def box5674_4_gram35_run40 : Option (Grid 12) := box5674_4_gram35_run40Rows.map Grid.ofRows
private theorem box5674_4_gram35_run40_eq : (box5674_4_gram35_run32.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062)) = box5674_4_gram35_run40 := by decide +kernel

private def box5674_4_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run40.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190))).map Grid.toRows)
private def box5674_4_gram35_run48 : Option (Grid 12) := box5674_4_gram35_run48Rows.map Grid.ofRows
private theorem box5674_4_gram35_run48_eq : (box5674_4_gram35_run40.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190)) = box5674_4_gram35_run48 := by decide +kernel

private def box5674_4_gram35_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run48.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b184))).map Grid.toRows)
private def box5674_4_gram35_run56 : Option (Grid 12) := box5674_4_gram35_run56Rows.map Grid.ofRows
private theorem box5674_4_gram35_run56_eq : (box5674_4_gram35_run48.bind (run row5674Orientation.signs 8 0x713232b1b261b231213032103297b39672a5a295b184)) = box5674_4_gram35_run56 := by decide +kernel

private def box5674_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram35_run56.bind (run row5674Orientation.signs 3 0x713232b1b261))).map Grid.toRows)
private def box5674_4_gram35_run64 : Option (Grid 12) := box5674_4_gram35_run64Rows.map Grid.ofRows
private theorem box5674_4_gram35_run64_eq : (box5674_4_gram35_run56.bind (run row5674Orientation.signs 3 0x713232b1b261)) = box5674_4_gram35_run64 := by decide +kernel

private theorem box5674_4_gram35_run : box5674_4_gram34_left.bind (run row5674Orientation.signs 67 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b396827676937293a19390638043439140919031) = box5674_4_gram35_run64 :=
  run_from_eq row5674Orientation.signs 8 59 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b396827676937293a19390638043439140919031 box5674_4_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 51 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b3968276 box5674_4_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 43 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a2918291429140919261326180414290 box5674_4_gram35_run16_eq (run_from_eq row5674Orientation.signs 8 35 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432 box5674_4_gram35_run24_eq (run_from_eq row5674Orientation.signs 8 27 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210 box5674_4_gram35_run32_eq (run_from_eq row5674Orientation.signs 8 19 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062 box5674_4_gram35_run40_eq (run_from_eq row5674Orientation.signs 8 11 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190 box5674_4_gram35_run48_eq (run_from_eq row5674Orientation.signs 8 3 0x713232b1b261b231213032103297b39672a5a295b184 box5674_4_gram35_run56_eq (box5674_4_gram35_run64_eq))))))))

def box5674_4_gram35 : Tree 12 := .close 67 0x713232b1b261b231213032103297b39672a5a295b18472938192b162b932b291a29175902190b430b0a6b396b18495a28192b0625062b9326032b291a29182919870b4303210b0a6a176a295b184716395a28192b432a291829142914091926132618041429021909870b430a697a097b0a6b396827676937293a19390638043439140919031
private theorem box5674_4_gram35_checked : box5674_4_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram35_run (by decide +kernel)

private def box5674_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram34_right.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a13292612130a397b3963296b293a293b932))).map Grid.toRows)
private def box5674_4_gram36_run0 : Option (Grid 12) := box5674_4_gram36_run0Rows.map Grid.ofRows
private theorem box5674_4_gram36_run0_eq : (box5674_4_gram34_right.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a13292612130a397b3963296b293a293b932)) = box5674_4_gram36_run0 := by decide +kernel

private def box5674_4_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram36_run0.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a132))).map Grid.toRows)
private def box5674_4_gram36_run8 : Option (Grid 12) := box5674_4_gram36_run8Rows.map Grid.ofRows
private theorem box5674_4_gram36_run8_eq : (box5674_4_gram36_run0.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a132)) = box5674_4_gram36_run8 := by decide +kernel

private def box5674_4_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram36_run8.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a291926121303210))).map Grid.toRows)
private def box5674_4_gram36_run16 : Option (Grid 12) := box5674_4_gram36_run16Rows.map Grid.ofRows
private theorem box5674_4_gram36_run16_eq : (box5674_4_gram36_run8.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a291926121303210)) = box5674_4_gram36_run16 := by decide +kernel

private def box5674_4_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram36_run16.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2))).map Grid.toRows)
private def box5674_4_gram36_run24 : Option (Grid 12) := box5674_4_gram36_run24Rows.map Grid.ofRows
private theorem box5674_4_gram36_run24_eq : (box5674_4_gram36_run16.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2)) = box5674_4_gram36_run24 := by decide +kernel

private def box5674_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram36_run24.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a2957293))).map Grid.toRows)
private def box5674_4_gram36_run32 : Option (Grid 12) := box5674_4_gram36_run32Rows.map Grid.ofRows
private theorem box5674_4_gram36_run32_eq : (box5674_4_gram36_run24.bind (run row5674Orientation.signs 8 0x9372973292612130321092a7329772a5a2957293)) = box5674_4_gram36_run32 := by decide +kernel

private def box5674_4_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram36_run32.bind (run row5674Orientation.signs 2 0x93729732))).map Grid.toRows)
private def box5674_4_gram36_run40 : Option (Grid 12) := box5674_4_gram36_run40Rows.map Grid.ofRows
private theorem box5674_4_gram36_run40_eq : (box5674_4_gram36_run32.bind (run row5674Orientation.signs 2 0x93729732)) = box5674_4_gram36_run40 := by decide +kernel

private theorem box5674_4_gram36_run : box5674_4_gram34_right.bind (run row5674Orientation.signs 42 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a13292612130a397b3963296b293a293b932) = box5674_4_gram36_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a13292612130a397b3963296b293a293b932 box5674_4_gram36_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a132 box5674_4_gram36_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a291926121303210 box5674_4_gram36_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2 box5674_4_gram36_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x9372973292612130321092a7329772a5a2957293 box5674_4_gram36_run32_eq (box5674_4_gram36_run40_eq)))))

def box5674_4_gram36 : Tree 12 := .close 42 0x9372973292612130321092a7329772a5a295729395a2a291759021303210a1b3906395a2b1625062a1326032a2919261213032103296a295a1b3b2a3ba9395a2b162a13292612130a397b3963296b293a293b932
private theorem box5674_4_gram36_checked : box5674_4_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram36_run (by decide +kernel)

def box5674_4_gram34 : Tree 12 := .split 3 0x804140314391 3 9 (-148207702413161) box5674_4_gram35 box5674_4_gram36
private theorem box5674_4_gram34_checked : box5674_4_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram34_run box5674_4_gram34_left_eq box5674_4_gram34_right_eq box5674_4_gram35_checked box5674_4_gram36_checked

def box5674_4_gram32 : Tree 12 := .split 9 0xa1b3a1737163a063b162b062a697a3977693 1 9 (39840235925652) box5674_4_gram33 box5674_4_gram34
private theorem box5674_4_gram32_checked : box5674_4_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram32_run box5674_4_gram32_left_eq box5674_4_gram32_right_eq box5674_4_gram33_checked box5674_4_gram34_checked

def box5674_4_gram26 : Tree 12 := .split 13 0xb263b396b932b263b396b932b263b3968276769372939063b932 7 9 (-135236266643703) box5674_4_gram27 box5674_4_gram32
private theorem box5674_4_gram26_checked : box5674_4_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram26_run box5674_4_gram26_left_eq box5674_4_gram26_right_eq box5674_4_gram27_checked box5674_4_gram32_checked

def box5674_4_gram22 : Tree 12 := .split 0 0x0 3 9 (-167350155833166) box5674_4_gram23 box5674_4_gram26
private theorem box5674_4_gram22_checked : box5674_4_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram22_run box5674_4_gram22_left_eq box5674_4_gram22_right_eq box5674_4_gram23_checked box5674_4_gram26_checked

private theorem box5674_4_gram37_run : box5674_4_gram21_right.bind (run row5674Orientation.signs 0 0x0) = box5674_4_gram21_right :=
  run_from_zero row5674Orientation.signs 0 box5674_4_gram21_right

private def box5674_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram21_right 0 0 3 9 (-158512719527784) false).map Grid.toRows)
private def box5674_4_gram37_left : Option (Grid 12) := box5674_4_gram37_leftRows.map Grid.ofRows
private theorem box5674_4_gram37_left_eq : splitChild? row5674Orientation.signs box5674_4_gram21_right 0 0 3 9 (-158512719527784) false = box5674_4_gram37_left := by decide +kernel

private def box5674_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram21_right 0 0 3 9 (-158512719527784) true).map Grid.toRows)
private def box5674_4_gram37_right : Option (Grid 12) := box5674_4_gram37_rightRows.map Grid.ofRows
private theorem box5674_4_gram37_right_eq : splitChild? row5674Orientation.signs box5674_4_gram21_right 0 0 3 9 (-158512719527784) true = box5674_4_gram37_right := by decide +kernel

private def box5674_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram37_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram38_run0 : Option (Grid 12) := box5674_4_gram38_run0Rows.map Grid.ofRows
private theorem box5674_4_gram38_run0_eq : (box5674_4_gram37_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram38_run0 := by decide +kernel

private theorem box5674_4_gram38_run : box5674_4_gram37_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram38_run0 :=
  box5674_4_gram38_run0_eq

def box5674_4_gram38 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram38_checked : box5674_4_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram38_run (by decide +kernel)

private def box5674_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram37_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063))).map Grid.toRows)
private def box5674_4_gram39_run0 : Option (Grid 12) := box5674_4_gram39_run0Rows.map Grid.ofRows
private theorem box5674_4_gram39_run0_eq : (box5674_4_gram37_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063)) = box5674_4_gram39_run0 := by decide +kernel

private theorem box5674_4_gram39_run : box5674_4_gram37_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063) = box5674_4_gram39_run0 :=
  box5674_4_gram39_run0_eq

private def box5674_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram39_run0 0 0 7 9 (-135236266643703) false).map Grid.toRows)
private def box5674_4_gram39_left : Option (Grid 12) := box5674_4_gram39_leftRows.map Grid.ofRows
private theorem box5674_4_gram39_left_eq : splitChild? row5674Orientation.signs box5674_4_gram39_run0 0 0 7 9 (-135236266643703) false = box5674_4_gram39_left := by decide +kernel

private def box5674_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram39_run0 0 0 7 9 (-135236266643703) true).map Grid.toRows)
private def box5674_4_gram39_right : Option (Grid 12) := box5674_4_gram39_rightRows.map Grid.ofRows
private theorem box5674_4_gram39_right_eq : splitChild? row5674Orientation.signs box5674_4_gram39_run0 0 0 7 9 (-135236266643703) true = box5674_4_gram39_right := by decide +kernel

private def box5674_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram39_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397))).map Grid.toRows)
private def box5674_4_gram40_run0 : Option (Grid 12) := box5674_4_gram40_run0Rows.map Grid.ofRows
private theorem box5674_4_gram40_run0_eq : (box5674_4_gram39_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397)) = box5674_4_gram40_run0 := by decide +kernel

private def box5674_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram40_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3))).map Grid.toRows)
private def box5674_4_gram40_run8 : Option (Grid 12) := box5674_4_gram40_run8Rows.map Grid.ofRows
private theorem box5674_4_gram40_run8_eq : (box5674_4_gram40_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3)) = box5674_4_gram40_run8 := by decide +kernel

private def box5674_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram40_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_4_gram40_run16 : Option (Grid 12) := box5674_4_gram40_run16Rows.map Grid.ofRows
private theorem box5674_4_gram40_run16_eq : (box5674_4_gram40_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2)) = box5674_4_gram40_run16 := by decide +kernel

private def box5674_4_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram40_run16.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295))).map Grid.toRows)
private def box5674_4_gram40_run24 : Option (Grid 12) := box5674_4_gram40_run24Rows.map Grid.ofRows
private theorem box5674_4_gram40_run24_eq : (box5674_4_gram40_run16.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32ba52a295)) = box5674_4_gram40_run24 := by decide +kernel

private theorem box5674_4_gram40_run : box5674_4_gram39_left.bind (run row5674Orientation.signs 32 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397) = box5674_4_gram40_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397 box5674_4_gram40_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3 box5674_4_gram40_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2 box5674_4_gram40_run16_eq (box5674_4_gram40_run24_eq)))

def box5674_4_gram40 : Tree 12 := .close 32 0x312032bab2a5a2b3b2a3ba32ba52a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a2b3b2a3ba52b932a295a2b3b2a395a2ba52a2b3b2a3ba93a293a397
private theorem box5674_4_gram40_checked : box5674_4_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram40_run (by decide +kernel)

private def box5674_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram39_right.bind (run row5674Orientation.signs 6 0x4290409191737163a3977693))).map Grid.toRows)
private def box5674_4_gram41_run0 : Option (Grid 12) := box5674_4_gram41_run0Rows.map Grid.ofRows
private theorem box5674_4_gram41_run0_eq : (box5674_4_gram39_right.bind (run row5674Orientation.signs 6 0x4290409191737163a3977693)) = box5674_4_gram41_run0 := by decide +kernel

private theorem box5674_4_gram41_run : box5674_4_gram39_right.bind (run row5674Orientation.signs 6 0x4290409191737163a3977693) = box5674_4_gram41_run0 :=
  box5674_4_gram41_run0_eq

private def box5674_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram41_run0 0 0 1 9 (78559083395901) false).map Grid.toRows)
private def box5674_4_gram41_left : Option (Grid 12) := box5674_4_gram41_leftRows.map Grid.ofRows
private theorem box5674_4_gram41_left_eq : splitChild? row5674Orientation.signs box5674_4_gram41_run0 0 0 1 9 (78559083395901) false = box5674_4_gram41_left := by decide +kernel

private def box5674_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram41_run0 0 0 1 9 (78559083395901) true).map Grid.toRows)
private def box5674_4_gram41_right : Option (Grid 12) := box5674_4_gram41_rightRows.map Grid.ofRows
private theorem box5674_4_gram41_right_eq : splitChild? row5674Orientation.signs box5674_4_gram41_run0 0 0 1 9 (78559083395901) true = box5674_4_gram41_right := by decide +kernel

private def box5674_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram41_left.bind (run row5674Orientation.signs 8 0x80418294b2a3ba9380434391429140919031))).map Grid.toRows)
private def box5674_4_gram42_run0 : Option (Grid 12) := box5674_4_gram42_run0Rows.map Grid.ofRows
private theorem box5674_4_gram42_run0_eq : (box5674_4_gram41_left.bind (run row5674Orientation.signs 8 0x80418294b2a3ba9380434391429140919031)) = box5674_4_gram42_run0 := by decide +kernel

private def box5674_4_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram42_run0.bind (run row5674Orientation.signs 1 0x8041))).map Grid.toRows)
private def box5674_4_gram42_run8 : Option (Grid 12) := box5674_4_gram42_run8Rows.map Grid.ofRows
private theorem box5674_4_gram42_run8_eq : (box5674_4_gram42_run0.bind (run row5674Orientation.signs 1 0x8041)) = box5674_4_gram42_run8 := by decide +kernel

private theorem box5674_4_gram42_run : box5674_4_gram41_left.bind (run row5674Orientation.signs 9 0x80418294b2a3ba9380434391429140919031) = box5674_4_gram42_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x80418294b2a3ba9380434391429140919031 box5674_4_gram42_run0_eq (box5674_4_gram42_run8_eq)

private def box5674_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram42_run8 0 0 3 9 (-143788984260470) false).map Grid.toRows)
private def box5674_4_gram42_left : Option (Grid 12) := box5674_4_gram42_leftRows.map Grid.ofRows
private theorem box5674_4_gram42_left_eq : splitChild? row5674Orientation.signs box5674_4_gram42_run8 0 0 3 9 (-143788984260470) false = box5674_4_gram42_left := by decide +kernel

private def box5674_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram42_run8 0 0 3 9 (-143788984260470) true).map Grid.toRows)
private def box5674_4_gram42_right : Option (Grid 12) := box5674_4_gram42_rightRows.map Grid.ofRows
private theorem box5674_4_gram42_right_eq : splitChild? row5674Orientation.signs box5674_4_gram42_run8 0 0 3 9 (-143788984260470) true = box5674_4_gram42_right := by decide +kernel

private def box5674_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram42_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram43_run0 : Option (Grid 12) := box5674_4_gram43_run0Rows.map Grid.ofRows
private theorem box5674_4_gram43_run0_eq : (box5674_4_gram42_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram43_run0 := by decide +kernel

private theorem box5674_4_gram43_run : box5674_4_gram42_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram43_run0 :=
  box5674_4_gram43_run0_eq

def box5674_4_gram43 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram43_checked : box5674_4_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram43_run (by decide +kernel)

private def box5674_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram42_right.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130a397b3963296b2a3ba939063b062b932))).map Grid.toRows)
private def box5674_4_gram44_run0 : Option (Grid 12) := box5674_4_gram44_run0Rows.map Grid.ofRows
private theorem box5674_4_gram44_run0_eq : (box5674_4_gram42_right.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130a397b3963296b2a3ba939063b062b932)) = box5674_4_gram44_run0 := by decide +kernel

private def box5674_4_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram44_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130))).map Grid.toRows)
private def box5674_4_gram44_run8 : Option (Grid 12) := box5674_4_gram44_run8Rows.map Grid.ofRows
private theorem box5674_4_gram44_run8_eq : (box5674_4_gram44_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130)) = box5674_4_gram44_run8 := by decide +kernel

private def box5674_4_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram44_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a193))).map Grid.toRows)
private def box5674_4_gram44_run16 : Option (Grid 12) := box5674_4_gram44_run16Rows.map Grid.ofRows
private theorem box5674_4_gram44_run16_eq : (box5674_4_gram44_run8.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a193)) = box5674_4_gram44_run16 := by decide +kernel

private def box5674_4_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram44_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291))).map Grid.toRows)
private def box5674_4_gram44_run24 : Option (Grid 12) := box5674_4_gram44_run24Rows.map Grid.ofRows
private theorem box5674_4_gram44_run24_eq : (box5674_4_gram44_run16.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b38192ba32b432a2918291)) = box5674_4_gram44_run24 := by decide +kernel

private def box5674_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram44_run24.bind (run row5674Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5674_4_gram44_run32 : Option (Grid 12) := box5674_4_gram44_run32Rows.map Grid.ofRows
private theorem box5674_4_gram44_run32_eq : (box5674_4_gram44_run24.bind (run row5674Orientation.signs 1 0x21b6)) = box5674_4_gram44_run32 := by decide +kernel

private theorem box5674_4_gram44_run : box5674_4_gram42_right.bind (run row5674Orientation.signs 33 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130a397b3963296b2a3ba939063b062b932) = box5674_4_gram44_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130a397b3963296b2a3ba939063b062b932 box5674_4_gram44_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130 box5674_4_gram44_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a193 box5674_4_gram44_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x21b6b2a5b184a2b38192ba32b432a2918291 box5674_4_gram44_run24_eq (box5674_4_gram44_run32_eq))))

def box5674_4_gram44 : Tree 12 := .close 33 0x21b6b2a5b184a2b38192ba32b432a2918291b261b23121303210b184a1b3ba93a1938192b162b432829142919870b4302130a397b3963296b2a3ba939063b062b932
private theorem box5674_4_gram44_checked : box5674_4_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram44_run (by decide +kernel)

def box5674_4_gram42 : Tree 12 := .split 9 0x80418294b2a3ba9380434391429140919031 3 9 (-143788984260470) box5674_4_gram43 box5674_4_gram44
private theorem box5674_4_gram42_checked : box5674_4_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram42_run box5674_4_gram42_left_eq box5674_4_gram42_right_eq box5674_4_gram43_checked box5674_4_gram44_checked

private def box5674_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram41_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_4_gram45_run0 : Option (Grid 12) := box5674_4_gram45_run0Rows.map Grid.ofRows
private theorem box5674_4_gram45_run0_eq : (box5674_4_gram41_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_4_gram45_run0 := by decide +kernel

private theorem box5674_4_gram45_run : box5674_4_gram41_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_4_gram45_run0 :=
  box5674_4_gram45_run0_eq

def box5674_4_gram45 : Tree 12 := .close 1 0x9031
private theorem box5674_4_gram45_checked : box5674_4_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram45_run (by decide +kernel)

def box5674_4_gram41 : Tree 12 := .split 6 0x4290409191737163a3977693 1 9 (78559083395901) box5674_4_gram42 box5674_4_gram45
private theorem box5674_4_gram41_checked : box5674_4_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram41_run box5674_4_gram41_left_eq box5674_4_gram41_right_eq box5674_4_gram42_checked box5674_4_gram45_checked

def box5674_4_gram39 : Tree 12 := .split 4 0xb396b932b2939063 7 9 (-135236266643703) box5674_4_gram40 box5674_4_gram41
private theorem box5674_4_gram39_checked : box5674_4_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram39_run box5674_4_gram39_left_eq box5674_4_gram39_right_eq box5674_4_gram40_checked box5674_4_gram41_checked

def box5674_4_gram37 : Tree 12 := .split 0 0x0 3 9 (-158512719527784) box5674_4_gram38 box5674_4_gram39
private theorem box5674_4_gram37_checked : box5674_4_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram37_run box5674_4_gram37_left_eq box5674_4_gram37_right_eq box5674_4_gram38_checked box5674_4_gram39_checked

def box5674_4_gram21 : Tree 12 := .split 0 0x0 1 9 (61775531923395) box5674_4_gram22 box5674_4_gram37
private theorem box5674_4_gram21_checked : box5674_4_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram21_run box5674_4_gram21_left_eq box5674_4_gram21_right_eq box5674_4_gram22_checked box5674_4_gram37_checked

def box5674_4_gram3 : Tree 12 := .split 0 0x0 7 9 (-158702531986861) box5674_4_gram4 box5674_4_gram21
private theorem box5674_4_gram3_checked : box5674_4_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram3_run box5674_4_gram3_left_eq box5674_4_gram3_right_eq box5674_4_gram4_checked box5674_4_gram21_checked

private def box5674_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram2_right.bind (run row5674Orientation.signs 8 0xb932321093212130321082b5a295b29393212130321095b6b932913260322130321021303296))).map Grid.toRows)
private def box5674_4_gram46_run0 : Option (Grid 12) := box5674_4_gram46_run0Rows.map Grid.ofRows
private theorem box5674_4_gram46_run0_eq : (box5674_4_gram2_right.bind (run row5674Orientation.signs 8 0xb932321093212130321082b5a295b29393212130321095b6b932913260322130321021303296)) = box5674_4_gram46_run0 := by decide +kernel

private def box5674_4_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram46_run0.bind (run row5674Orientation.signs 8 0xb932321093212130321082b5a295b293932121303210))).map Grid.toRows)
private def box5674_4_gram46_run8 : Option (Grid 12) := box5674_4_gram46_run8Rows.map Grid.ofRows
private theorem box5674_4_gram46_run8_eq : (box5674_4_gram46_run0.bind (run row5674Orientation.signs 8 0xb932321093212130321082b5a295b293932121303210)) = box5674_4_gram46_run8 := by decide +kernel

private def box5674_4_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram46_run8.bind (run row5674Orientation.signs 3 0xb93232109321))).map Grid.toRows)
private def box5674_4_gram46_run16 : Option (Grid 12) := box5674_4_gram46_run16Rows.map Grid.ofRows
private theorem box5674_4_gram46_run16_eq : (box5674_4_gram46_run8.bind (run row5674Orientation.signs 3 0xb93232109321)) = box5674_4_gram46_run16 := by decide +kernel

private theorem box5674_4_gram46_run : box5674_4_gram2_right.bind (run row5674Orientation.signs 19 0xb932321093212130321082b5a295b29393212130321095b6b932913260322130321021303296) = box5674_4_gram46_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xb932321093212130321082b5a295b29393212130321095b6b932913260322130321021303296 box5674_4_gram46_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xb932321093212130321082b5a295b293932121303210 box5674_4_gram46_run8_eq (box5674_4_gram46_run16_eq))

private def box5674_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram46_run16 0 0 7 9 (-158702531986861) false).map Grid.toRows)
private def box5674_4_gram46_left : Option (Grid 12) := box5674_4_gram46_leftRows.map Grid.ofRows
private theorem box5674_4_gram46_left_eq : splitChild? row5674Orientation.signs box5674_4_gram46_run16 0 0 7 9 (-158702531986861) false = box5674_4_gram46_left := by decide +kernel

private def box5674_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram46_run16 0 0 7 9 (-158702531986861) true).map Grid.toRows)
private def box5674_4_gram46_right : Option (Grid 12) := box5674_4_gram46_rightRows.map Grid.ofRows
private theorem box5674_4_gram46_right_eq : splitChild? row5674Orientation.signs box5674_4_gram46_run16 0 0 7 9 (-158702531986861) true = box5674_4_gram46_right := by decide +kernel

private def box5674_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram46_left.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3b2a3ba93a293819274a995b898a7a397))).map Grid.toRows)
private def box5674_4_gram47_run0 : Option (Grid 12) := box5674_4_gram47_run0Rows.map Grid.ofRows
private theorem box5674_4_gram47_run0_eq : (box5674_4_gram46_left.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3b2a3ba93a293819274a995b898a7a397)) = box5674_4_gram47_run0 := by decide +kernel

private def box5674_4_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run0.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3))).map Grid.toRows)
private def box5674_4_gram47_run8 : Option (Grid 12) := box5674_4_gram47_run8Rows.map Grid.ofRows
private theorem box5674_4_gram47_run8_eq : (box5674_4_gram47_run0.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3)) = box5674_4_gram47_run8 := by decide +kernel

private def box5674_4_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run8.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3))).map Grid.toRows)
private def box5674_4_gram47_run16 : Option (Grid 12) := box5674_4_gram47_run16Rows.map Grid.ofRows
private theorem box5674_4_gram47_run16_eq : (box5674_4_gram47_run8.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3)) = box5674_4_gram47_run16 := by decide +kernel

private def box5674_4_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run16.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3))).map Grid.toRows)
private def box5674_4_gram47_run24 : Option (Grid 12) := box5674_4_gram47_run24Rows.map Grid.ofRows
private theorem box5674_4_gram47_run24_eq : (box5674_4_gram47_run16.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3)) = box5674_4_gram47_run24 := by decide +kernel

private def box5674_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run24.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2))).map Grid.toRows)
private def box5674_4_gram47_run32 : Option (Grid 12) := box5674_4_gram47_run32Rows.map Grid.ofRows
private theorem box5674_4_gram47_run32_eq : (box5674_4_gram47_run24.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2)) = box5674_4_gram47_run32 := by decide +kernel

private def box5674_4_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run32.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3))).map Grid.toRows)
private def box5674_4_gram47_run40 : Option (Grid 12) := box5674_4_gram47_run40Rows.map Grid.ofRows
private theorem box5674_4_gram47_run40_eq : (box5674_4_gram47_run32.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3)) = box5674_4_gram47_run40 := by decide +kernel

private def box5674_4_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run40.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a9))).map Grid.toRows)
private def box5674_4_gram47_run48 : Option (Grid 12) := box5674_4_gram47_run48Rows.map Grid.ofRows
private theorem box5674_4_gram47_run48_eq : (box5674_4_gram47_run40.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a9)) = box5674_4_gram47_run48 := by decide +kernel

private def box5674_4_gram47_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run48.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a3))).map Grid.toRows)
private def box5674_4_gram47_run56 : Option (Grid 12) := box5674_4_gram47_run56Rows.map Grid.ofRows
private theorem box5674_4_gram47_run56_eq : (box5674_4_gram47_run48.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a3)) = box5674_4_gram47_run56 := by decide +kernel

private def box5674_4_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run56.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162))).map Grid.toRows)
private def box5674_4_gram47_run64 : Option (Grid 12) := box5674_4_gram47_run64Rows.map Grid.ofRows
private theorem box5674_4_gram47_run64_eq : (box5674_4_gram47_run56.bind (run row5674Orientation.signs 8 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162)) = box5674_4_gram47_run64 := by decide +kernel

private def box5674_4_gram47_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_run64.bind (run row5674Orientation.signs 2 0xa3973296))).map Grid.toRows)
private def box5674_4_gram47_run72 : Option (Grid 12) := box5674_4_gram47_run72Rows.map Grid.ofRows
private theorem box5674_4_gram47_run72_eq : (box5674_4_gram47_run64.bind (run row5674Orientation.signs 2 0xa3973296)) = box5674_4_gram47_run72 := by decide +kernel

private theorem box5674_4_gram47_run : box5674_4_gram46_left.bind (run row5674Orientation.signs 74 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3b2a3ba93a293819274a995b898a7a397) = box5674_4_gram47_run72 :=
  run_from_eq row5674Orientation.signs 8 66 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3b2a3ba93a293819274a995b898a7a397 box5674_4_gram47_run0_eq (run_from_eq row5674Orientation.signs 8 58 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3 box5674_4_gram47_run8_eq (run_from_eq row5674Orientation.signs 8 50 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3 box5674_4_gram47_run16_eq (run_from_eq row5674Orientation.signs 8 42 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3 box5674_4_gram47_run24_eq (run_from_eq row5674Orientation.signs 8 34 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2 box5674_4_gram47_run32_eq (run_from_eq row5674Orientation.signs 8 26 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3 box5674_4_gram47_run40_eq (run_from_eq row5674Orientation.signs 8 18 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a9 box5674_4_gram47_run48_eq (run_from_eq row5674Orientation.signs 8 10 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a3 box5674_4_gram47_run56_eq (run_from_eq row5674Orientation.signs 8 2 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162 box5674_4_gram47_run64_eq (box5674_4_gram47_run72_eq)))))))))

private def box5674_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram47_run72 0 0 1 9 (71496401083347) false).map Grid.toRows)
private def box5674_4_gram47_left : Option (Grid 12) := box5674_4_gram47_leftRows.map Grid.ofRows
private theorem box5674_4_gram47_left_eq : splitChild? row5674Orientation.signs box5674_4_gram47_run72 0 0 1 9 (71496401083347) false = box5674_4_gram47_left := by decide +kernel

private def box5674_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram47_run72 0 0 1 9 (71496401083347) true).map Grid.toRows)
private def box5674_4_gram47_right : Option (Grid 12) := box5674_4_gram47_rightRows.map Grid.ofRows
private theorem box5674_4_gram47_right_eq : splitChild? row5674Orientation.signs box5674_4_gram47_run72 0 0 1 9 (71496401083347) true = box5674_4_gram47_right := by decide +kernel

private def box5674_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_left.bind (run row5674Orientation.signs 3 0xba3232b12130))).map Grid.toRows)
private def box5674_4_gram48_run0 : Option (Grid 12) := box5674_4_gram48_run0Rows.map Grid.ofRows
private theorem box5674_4_gram48_run0_eq : (box5674_4_gram47_left.bind (run row5674Orientation.signs 3 0xba3232b12130)) = box5674_4_gram48_run0 := by decide +kernel

private theorem box5674_4_gram48_run : box5674_4_gram47_left.bind (run row5674Orientation.signs 3 0xba3232b12130) = box5674_4_gram48_run0 :=
  box5674_4_gram48_run0_eq

def box5674_4_gram48 : Tree 12 := .close 3 0xba3232b12130
private theorem box5674_4_gram48_checked : box5674_4_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram48_run (by decide +kernel)

private def box5674_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram47_right.bind (run row5674Orientation.signs 3 0xba3232b12130))).map Grid.toRows)
private def box5674_4_gram49_run0 : Option (Grid 12) := box5674_4_gram49_run0Rows.map Grid.ofRows
private theorem box5674_4_gram49_run0_eq : (box5674_4_gram47_right.bind (run row5674Orientation.signs 3 0xba3232b12130)) = box5674_4_gram49_run0 := by decide +kernel

private theorem box5674_4_gram49_run : box5674_4_gram47_right.bind (run row5674Orientation.signs 3 0xba3232b12130) = box5674_4_gram49_run0 :=
  box5674_4_gram49_run0_eq

def box5674_4_gram49 : Tree 12 := .close 3 0xba3232b12130
private theorem box5674_4_gram49_checked : box5674_4_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram49_run (by decide +kernel)

def box5674_4_gram47 : Tree 12 := .split 74 0xa3973296b2a592a5b184a2b3b2a3a3b2b3a2b162ba52b47093a7a397b796a295a2b3b2a37693a3b295a2b062ba52b932403143a993a7a2b3b2a3a3b2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a2b3b2a3a3b2ba52a2b3b2a3a3b2ba52a2b3b2a3ba52a2b3b2a3ba93b932a295a2b3b2a3ba93a293819274a995b898a7a397 1 9 (71496401083347) box5674_4_gram48 box5674_4_gram49
private theorem box5674_4_gram47_checked : box5674_4_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram47_run box5674_4_gram47_left_eq box5674_4_gram47_right_eq box5674_4_gram48_checked box5674_4_gram49_checked

private def box5674_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram46_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_4_gram50_run0 : Option (Grid 12) := box5674_4_gram50_run0Rows.map Grid.ofRows
private theorem box5674_4_gram50_run0_eq : (box5674_4_gram46_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_4_gram50_run0 := by decide +kernel

private theorem box5674_4_gram50_run : box5674_4_gram46_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_4_gram50_run0 :=
  box5674_4_gram50_run0_eq

private def box5674_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram50_run0 0 0 1 9 (71267569571142) false).map Grid.toRows)
private def box5674_4_gram50_left : Option (Grid 12) := box5674_4_gram50_leftRows.map Grid.ofRows
private theorem box5674_4_gram50_left_eq : splitChild? row5674Orientation.signs box5674_4_gram50_run0 0 0 1 9 (71267569571142) false = box5674_4_gram50_left := by decide +kernel

private def box5674_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram50_run0 0 0 1 9 (71267569571142) true).map Grid.toRows)
private def box5674_4_gram50_right : Option (Grid 12) := box5674_4_gram50_rightRows.map Grid.ofRows
private theorem box5674_4_gram50_right_eq : splitChild? row5674Orientation.signs box5674_4_gram50_run0 0 0 1 9 (71267569571142) true = box5674_4_gram50_right := by decide +kernel

private def box5674_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram50_left.bind (run row5674Orientation.signs 8 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93a3b295a2b932b396a2b3ba93b2939321))).map Grid.toRows)
private def box5674_4_gram51_run0 : Option (Grid 12) := box5674_4_gram51_run0Rows.map Grid.ofRows
private theorem box5674_4_gram51_run0_eq : (box5674_4_gram50_left.bind (run row5674Orientation.signs 8 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93a3b295a2b932b396a2b3ba93b2939321)) = box5674_4_gram51_run0 := by decide +kernel

private def box5674_4_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram51_run0.bind (run row5674Orientation.signs 8 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_4_gram51_run8 : Option (Grid 12) := box5674_4_gram51_run8Rows.map Grid.ofRows
private theorem box5674_4_gram51_run8_eq : (box5674_4_gram51_run0.bind (run row5674Orientation.signs 8 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93)) = box5674_4_gram51_run8 := by decide +kernel

private def box5674_4_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram51_run8.bind (run row5674Orientation.signs 5 0xba3232bab2a5a295a2b3))).map Grid.toRows)
private def box5674_4_gram51_run16 : Option (Grid 12) := box5674_4_gram51_run16Rows.map Grid.ofRows
private theorem box5674_4_gram51_run16_eq : (box5674_4_gram51_run8.bind (run row5674Orientation.signs 5 0xba3232bab2a5a295a2b3)) = box5674_4_gram51_run16 := by decide +kernel

private theorem box5674_4_gram51_run : box5674_4_gram50_left.bind (run row5674Orientation.signs 21 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93a3b295a2b932b396a2b3ba93b2939321) = box5674_4_gram51_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93a3b295a2b932b396a2b3ba93b2939321 box5674_4_gram51_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93 box5674_4_gram51_run8_eq (box5674_4_gram51_run16_eq))

def box5674_4_gram51 : Tree 12 := .close 21 0xba3232bab2a5a295a2b3b2a395a2ba32b396a295a2b3b2a3ba93a3b295a2b932b396a2b3ba93b2939321
private theorem box5674_4_gram51_checked : box5674_4_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram51_run (by decide +kernel)

private def box5674_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram50_right.bind (run row5674Orientation.signs 3 0xb06240919063))).map Grid.toRows)
private def box5674_4_gram52_run0 : Option (Grid 12) := box5674_4_gram52_run0Rows.map Grid.ofRows
private theorem box5674_4_gram52_run0_eq : (box5674_4_gram50_right.bind (run row5674Orientation.signs 3 0xb06240919063)) = box5674_4_gram52_run0 := by decide +kernel

private theorem box5674_4_gram52_run : box5674_4_gram50_right.bind (run row5674Orientation.signs 3 0xb06240919063) = box5674_4_gram52_run0 :=
  box5674_4_gram52_run0_eq

private def box5674_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram52_run0 0 0 3 9 (-99089299261972) false).map Grid.toRows)
private def box5674_4_gram52_left : Option (Grid 12) := box5674_4_gram52_leftRows.map Grid.ofRows
private theorem box5674_4_gram52_left_eq : splitChild? row5674Orientation.signs box5674_4_gram52_run0 0 0 3 9 (-99089299261972) false = box5674_4_gram52_left := by decide +kernel

private def box5674_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_4_gram52_run0 0 0 3 9 (-99089299261972) true).map Grid.toRows)
private def box5674_4_gram52_right : Option (Grid 12) := box5674_4_gram52_rightRows.map Grid.ofRows
private theorem box5674_4_gram52_right_eq : splitChild? row5674Orientation.signs box5674_4_gram52_run0 0 0 3 9 (-99089299261972) true = box5674_4_gram52_right := by decide +kernel

private def box5674_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram52_left.bind (run row5674Orientation.signs 8 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3b2a3ba93b793b93240917490b3969063))).map Grid.toRows)
private def box5674_4_gram53_run0 : Option (Grid 12) := box5674_4_gram53_run0Rows.map Grid.ofRows
private theorem box5674_4_gram53_run0_eq : (box5674_4_gram52_left.bind (run row5674Orientation.signs 8 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3b2a3ba93b793b93240917490b3969063)) = box5674_4_gram53_run0 := by decide +kernel

private def box5674_4_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram53_run0.bind (run row5674Orientation.signs 8 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3))).map Grid.toRows)
private def box5674_4_gram53_run8 : Option (Grid 12) := box5674_4_gram53_run8Rows.map Grid.ofRows
private theorem box5674_4_gram53_run8_eq : (box5674_4_gram53_run0.bind (run row5674Orientation.signs 8 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3)) = box5674_4_gram53_run8 := by decide +kernel

private def box5674_4_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram53_run8.bind (run row5674Orientation.signs 4 0xb194b162b261b921))).map Grid.toRows)
private def box5674_4_gram53_run16 : Option (Grid 12) := box5674_4_gram53_run16Rows.map Grid.ofRows
private theorem box5674_4_gram53_run16_eq : (box5674_4_gram53_run8.bind (run row5674Orientation.signs 4 0xb194b162b261b921)) = box5674_4_gram53_run16 := by decide +kernel

private theorem box5674_4_gram53_run : box5674_4_gram52_left.bind (run row5674Orientation.signs 20 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3b2a3ba93b793b93240917490b3969063) = box5674_4_gram53_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3b2a3ba93b793b93240917490b3969063 box5674_4_gram53_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3 box5674_4_gram53_run8_eq (box5674_4_gram53_run16_eq))

def box5674_4_gram53 : Tree 12 := .close 20 0xb194b162b261b921b194b2a3ba93a3b2b162b932b470a2b3b2a3ba93b793b93240917490b3969063
private theorem box5674_4_gram53_checked : box5674_4_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box5674_4_gram53_run (by decide +kernel)

private def box5674_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram52_right.bind (run row5674Orientation.signs 8 0xb194b162b4702130b79632967693b293b932))).map Grid.toRows)
private def box5674_4_gram54_run0 : Option (Grid 12) := box5674_4_gram54_run0Rows.map Grid.ofRows
private theorem box5674_4_gram54_run0_eq : (box5674_4_gram52_right.bind (run row5674Orientation.signs 8 0xb194b162b4702130b79632967693b293b932)) = box5674_4_gram54_run0 := by decide +kernel

private def box5674_4_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_4_gram54_run0.bind (run row5674Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5674_4_gram54_run8 : Option (Grid 12) := box5674_4_gram54_run8Rows.map Grid.ofRows
private theorem box5674_4_gram54_run8_eq : (box5674_4_gram54_run0.bind (run row5674Orientation.signs 1 0xb194)) = box5674_4_gram54_run8 := by decide +kernel

private theorem box5674_4_gram54_run : box5674_4_gram52_right.bind (run row5674Orientation.signs 9 0xb194b162b4702130b79632967693b293b932) = box5674_4_gram54_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb194b162b4702130b79632967693b293b932 box5674_4_gram54_run0_eq (box5674_4_gram54_run8_eq)

def box5674_4_gram54 : Tree 12 := .close 9 0xb194b162b4702130b79632967693b293b932
private theorem box5674_4_gram54_checked : box5674_4_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box5674_4_gram54_run (by decide +kernel)

def box5674_4_gram52 : Tree 12 := .split 3 0xb06240919063 3 9 (-99089299261972) box5674_4_gram53 box5674_4_gram54
private theorem box5674_4_gram52_checked : box5674_4_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram52_run box5674_4_gram52_left_eq box5674_4_gram52_right_eq box5674_4_gram53_checked box5674_4_gram54_checked

def box5674_4_gram50 : Tree 12 := .split 1 0xa397 1 9 (71267569571142) box5674_4_gram51 box5674_4_gram52
private theorem box5674_4_gram50_checked : box5674_4_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram50_run box5674_4_gram50_left_eq box5674_4_gram50_right_eq box5674_4_gram51_checked box5674_4_gram52_checked

def box5674_4_gram46 : Tree 12 := .split 19 0xb932321093212130321082b5a295b29393212130321095b6b932913260322130321021303296 7 9 (-158702531986861) box5674_4_gram47 box5674_4_gram50
private theorem box5674_4_gram46_checked : box5674_4_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_4_gram46_run box5674_4_gram46_left_eq box5674_4_gram46_right_eq box5674_4_gram47_checked box5674_4_gram50_checked

def box5674_4_gram2 : Tree 12 := .split 0 0x0 3 9 (-129065248993155) box5674_4_gram3 box5674_4_gram46
theorem box5674_4_gram2_checked : box5674_4_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_4_gram2_run box5674_4_gram2_left_eq box5674_4_gram2_right_eq box5674_4_gram3_checked box5674_4_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
