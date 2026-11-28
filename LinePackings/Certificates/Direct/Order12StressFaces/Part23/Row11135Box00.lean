module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11135_0_start : Option (Grid 12) := box11135_0_startRows.map Grid.ofRows
private theorem box11135_0_start_eq : (some (angleStart row11135Pattern row11135Cuts (203787883138514, 204157319045446))) = box11135_0_start := by decide +kernel

private def box11135_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_start.bind (run row11135Orientation.signs 4 0x321065b22140b265))).map Grid.toRows)
private def box11135_0_gram0_run0 : Option (Grid 12) := box11135_0_gram0_run0Rows.map Grid.ofRows
private theorem box11135_0_gram0_run0_eq : (box11135_0_start.bind (run row11135Orientation.signs 4 0x321065b22140b265)) = box11135_0_gram0_run0 := by decide +kernel

private theorem box11135_0_gram0_run : box11135_0_start.bind (run row11135Orientation.signs 4 0x321065b22140b265) = box11135_0_gram0_run0 :=
  box11135_0_gram0_run0_eq

private def box11135_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram0_run0 0 0 3 6 (111320701832466) false).map Grid.toRows)
private def box11135_0_gram0_left : Option (Grid 12) := box11135_0_gram0_leftRows.map Grid.ofRows
private theorem box11135_0_gram0_left_eq : splitChild? row11135Orientation.signs box11135_0_gram0_run0 0 0 3 6 (111320701832466) false = box11135_0_gram0_left := by decide +kernel

private def box11135_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram0_run0 0 0 3 6 (111320701832466) true).map Grid.toRows)
private def box11135_0_gram0_right : Option (Grid 12) := box11135_0_gram0_rightRows.map Grid.ofRows
private theorem box11135_0_gram0_right_eq : splitChild? row11135Orientation.signs box11135_0_gram0_run0 0 0 3 6 (111320701832466) true = box11135_0_gram0_right := by decide +kernel

private theorem box11135_0_gram1_run : box11135_0_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_0_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_0_gram0_left

private def box11135_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram0_left 0 0 3 4 (98629372087334) false).map Grid.toRows)
private def box11135_0_gram1_left : Option (Grid 12) := box11135_0_gram1_leftRows.map Grid.ofRows
private theorem box11135_0_gram1_left_eq : splitChild? row11135Orientation.signs box11135_0_gram0_left 0 0 3 4 (98629372087334) false = box11135_0_gram1_left := by decide +kernel

private def box11135_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram0_left 0 0 3 4 (98629372087334) true).map Grid.toRows)
private def box11135_0_gram1_right : Option (Grid 12) := box11135_0_gram1_rightRows.map Grid.ofRows
private theorem box11135_0_gram1_right_eq : splitChild? row11135Orientation.signs box11135_0_gram0_left 0 0 3 4 (98629372087334) true = box11135_0_gram1_right := by decide +kernel

private theorem box11135_0_gram2_run : box11135_0_gram1_left.bind (run row11135Orientation.signs 0 0x0) = box11135_0_gram1_left :=
  run_from_zero row11135Orientation.signs 0 box11135_0_gram1_left

private def box11135_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram1_left 0 0 3 6 (64902393225976) false).map Grid.toRows)
private def box11135_0_gram2_left : Option (Grid 12) := box11135_0_gram2_leftRows.map Grid.ofRows
private theorem box11135_0_gram2_left_eq : splitChild? row11135Orientation.signs box11135_0_gram1_left 0 0 3 6 (64902393225976) false = box11135_0_gram2_left := by decide +kernel

private def box11135_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram1_left 0 0 3 6 (64902393225976) true).map Grid.toRows)
private def box11135_0_gram2_right : Option (Grid 12) := box11135_0_gram2_rightRows.map Grid.ofRows
private theorem box11135_0_gram2_right_eq : splitChild? row11135Orientation.signs box11135_0_gram1_left 0 0 3 6 (64902393225976) true = box11135_0_gram2_right := by decide +kernel

private def box11135_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram2_left.bind (run row11135Orientation.signs 5 0xb398b9a7b3769364ba63))).map Grid.toRows)
private def box11135_0_gram3_run0 : Option (Grid 12) := box11135_0_gram3_run0Rows.map Grid.ofRows
private theorem box11135_0_gram3_run0_eq : (box11135_0_gram2_left.bind (run row11135Orientation.signs 5 0xb398b9a7b3769364ba63)) = box11135_0_gram3_run0 := by decide +kernel

private theorem box11135_0_gram3_run : box11135_0_gram2_left.bind (run row11135Orientation.signs 5 0xb398b9a7b3769364ba63) = box11135_0_gram3_run0 :=
  box11135_0_gram3_run0_eq

def box11135_0_gram3 : Tree 12 := .close 5 0xb398b9a7b3769364ba63
private theorem box11135_0_gram3_checked : box11135_0_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_0_gram3_run (by decide +kernel)

private def box11135_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram2_right.bind (run row11135Orientation.signs 4 0x93b8b9a7b376ba63))).map Grid.toRows)
private def box11135_0_gram4_run0 : Option (Grid 12) := box11135_0_gram4_run0Rows.map Grid.ofRows
private theorem box11135_0_gram4_run0_eq : (box11135_0_gram2_right.bind (run row11135Orientation.signs 4 0x93b8b9a7b376ba63)) = box11135_0_gram4_run0 := by decide +kernel

private theorem box11135_0_gram4_run : box11135_0_gram2_right.bind (run row11135Orientation.signs 4 0x93b8b9a7b376ba63) = box11135_0_gram4_run0 :=
  box11135_0_gram4_run0_eq

private def box11135_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram4_run0 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11135_0_gram4_left : Option (Grid 12) := box11135_0_gram4_leftRows.map Grid.ofRows
private theorem box11135_0_gram4_left_eq : splitChild? row11135Orientation.signs box11135_0_gram4_run0 0 0 3 4 (56119625080622) false = box11135_0_gram4_left := by decide +kernel

private def box11135_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram4_run0 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11135_0_gram4_right : Option (Grid 12) := box11135_0_gram4_rightRows.map Grid.ofRows
private theorem box11135_0_gram4_right_eq : splitChild? row11135Orientation.signs box11135_0_gram4_run0 0 0 3 4 (56119625080622) true = box11135_0_gram4_right := by decide +kernel

private def box11135_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram4_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643))).map Grid.toRows)
private def box11135_0_gram5_run0 : Option (Grid 12) := box11135_0_gram5_run0Rows.map Grid.ofRows
private theorem box11135_0_gram5_run0_eq : (box11135_0_gram4_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643)) = box11135_0_gram5_run0 := by decide +kernel

private theorem box11135_0_gram5_run : box11135_0_gram4_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3a6ba63a643) = box11135_0_gram5_run0 :=
  box11135_0_gram5_run0_eq

def box11135_0_gram5 : Tree 12 := .close 6 0x946393b8b9a7b3a6ba63a643
private theorem box11135_0_gram5_checked : box11135_0_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11135_0_gram5_run (by decide +kernel)

private def box11135_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram4_right.bind (run row11135Orientation.signs 16 0x32b6b2a5ba32b398b9a7ba63b2639362a6329264a2734263a243924332404031))).map Grid.toRows)
private def box11135_0_gram6_run0 : Option (Grid 12) := box11135_0_gram6_run0Rows.map Grid.ofRows
private theorem box11135_0_gram6_run0_eq : (box11135_0_gram4_right.bind (run row11135Orientation.signs 16 0x32b6b2a5ba32b398b9a7ba63b2639362a6329264a2734263a243924332404031)) = box11135_0_gram6_run0 := by decide +kernel

private theorem box11135_0_gram6_run : box11135_0_gram4_right.bind (run row11135Orientation.signs 16 0x32b6b2a5ba32b398b9a7ba63b2639362a6329264a2734263a243924332404031) = box11135_0_gram6_run0 :=
  box11135_0_gram6_run0_eq

def box11135_0_gram6 : Tree 12 := .close 16 0x32b6b2a5ba32b398b9a7ba63b2639362a6329264a2734263a243924332404031
private theorem box11135_0_gram6_checked : box11135_0_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_0_gram6_run (by decide +kernel)

def box11135_0_gram4 : Tree 12 := .split 4 0x93b8b9a7b376ba63 3 4 (56119625080622) box11135_0_gram5 box11135_0_gram6
private theorem box11135_0_gram4_checked : box11135_0_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_0_gram4_run box11135_0_gram4_left_eq box11135_0_gram4_right_eq box11135_0_gram5_checked box11135_0_gram6_checked

def box11135_0_gram2 : Tree 12 := .split 0 0x0 3 6 (64902393225976) box11135_0_gram3 box11135_0_gram4
private theorem box11135_0_gram2_checked : box11135_0_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_0_gram2_run box11135_0_gram2_left_eq box11135_0_gram2_right_eq box11135_0_gram3_checked box11135_0_gram4_checked

private def box11135_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_0_gram7_run0 : Option (Grid 12) := box11135_0_gram7_run0Rows.map Grid.ofRows
private theorem box11135_0_gram7_run0_eq : (box11135_0_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_0_gram7_run0 := by decide +kernel

private theorem box11135_0_gram7_run : box11135_0_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_0_gram7_run0 :=
  box11135_0_gram7_run0_eq

def box11135_0_gram7 : Tree 12 := .close 1 0x3041
private theorem box11135_0_gram7_checked : box11135_0_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_0_gram7_run (by decide +kernel)

def box11135_0_gram1 : Tree 12 := .split 0 0x0 3 4 (98629372087334) box11135_0_gram2 box11135_0_gram7
private theorem box11135_0_gram1_checked : box11135_0_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_0_gram1_run box11135_0_gram1_left_eq box11135_0_gram1_right_eq box11135_0_gram2_checked box11135_0_gram7_checked

private def box11135_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362))).map Grid.toRows)
private def box11135_0_gram8_run0 : Option (Grid 12) := box11135_0_gram8_run0Rows.map Grid.ofRows
private theorem box11135_0_gram8_run0_eq : (box11135_0_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362)) = box11135_0_gram8_run0 := by decide +kernel

private theorem box11135_0_gram8_run : box11135_0_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362) = box11135_0_gram8_run0 :=
  box11135_0_gram8_run0_eq

private def box11135_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram8_run0 0 0 3 4 (71488327862629) false).map Grid.toRows)
private def box11135_0_gram8_left : Option (Grid 12) := box11135_0_gram8_leftRows.map Grid.ofRows
private theorem box11135_0_gram8_left_eq : splitChild? row11135Orientation.signs box11135_0_gram8_run0 0 0 3 4 (71488327862629) false = box11135_0_gram8_left := by decide +kernel

private def box11135_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram8_run0 0 0 3 4 (71488327862629) true).map Grid.toRows)
private def box11135_0_gram8_right : Option (Grid 12) := box11135_0_gram8_rightRows.map Grid.ofRows
private theorem box11135_0_gram8_right_eq : splitChild? row11135Orientation.signs box11135_0_gram8_run0 0 0 3 4 (71488327862629) true = box11135_0_gram8_right := by decide +kernel

private def box11135_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram8_left.bind (run row11135Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11135_0_gram9_run0 : Option (Grid 12) := box11135_0_gram9_run0Rows.map Grid.ofRows
private theorem box11135_0_gram9_run0_eq : (box11135_0_gram8_left.bind (run row11135Orientation.signs 2 0x32404031)) = box11135_0_gram9_run0 := by decide +kernel

private theorem box11135_0_gram9_run : box11135_0_gram8_left.bind (run row11135Orientation.signs 2 0x32404031) = box11135_0_gram9_run0 :=
  box11135_0_gram9_run0_eq

private def box11135_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram9_run0 0 0 3 6 (147382991904808) false).map Grid.toRows)
private def box11135_0_gram9_left : Option (Grid 12) := box11135_0_gram9_leftRows.map Grid.ofRows
private theorem box11135_0_gram9_left_eq : splitChild? row11135Orientation.signs box11135_0_gram9_run0 0 0 3 6 (147382991904808) false = box11135_0_gram9_left := by decide +kernel

private def box11135_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram9_run0 0 0 3 6 (147382991904808) true).map Grid.toRows)
private def box11135_0_gram9_right : Option (Grid 12) := box11135_0_gram9_rightRows.map Grid.ofRows
private theorem box11135_0_gram9_right_eq : splitChild? row11135Orientation.signs box11135_0_gram9_run0 0 0 3 6 (147382991904808) true = box11135_0_gram9_right := by decide +kernel

private theorem box11135_0_gram10_run : box11135_0_gram9_left.bind (run row11135Orientation.signs 0 0x0) = box11135_0_gram9_left :=
  run_from_zero row11135Orientation.signs 0 box11135_0_gram9_left

private def box11135_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram9_left 0 0 3 4 (42549102968269) false).map Grid.toRows)
private def box11135_0_gram10_left : Option (Grid 12) := box11135_0_gram10_leftRows.map Grid.ofRows
private theorem box11135_0_gram10_left_eq : splitChild? row11135Orientation.signs box11135_0_gram9_left 0 0 3 4 (42549102968269) false = box11135_0_gram10_left := by decide +kernel

private def box11135_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram9_left 0 0 3 4 (42549102968269) true).map Grid.toRows)
private def box11135_0_gram10_right : Option (Grid 12) := box11135_0_gram10_rightRows.map Grid.ofRows
private theorem box11135_0_gram10_right_eq : splitChild? row11135Orientation.signs box11135_0_gram9_left 0 0 3 4 (42549102968269) true = box11135_0_gram10_right := by decide +kernel

private def box11135_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram10_left.bind (run row11135Orientation.signs 6 0x743282737263a24332404031))).map Grid.toRows)
private def box11135_0_gram11_run0 : Option (Grid 12) := box11135_0_gram11_run0Rows.map Grid.ofRows
private theorem box11135_0_gram11_run0_eq : (box11135_0_gram10_left.bind (run row11135Orientation.signs 6 0x743282737263a24332404031)) = box11135_0_gram11_run0 := by decide +kernel

private theorem box11135_0_gram11_run : box11135_0_gram10_left.bind (run row11135Orientation.signs 6 0x743282737263a24332404031) = box11135_0_gram11_run0 :=
  box11135_0_gram11_run0_eq

private def box11135_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram11_run0 0 0 3 6 (129351846868637) false).map Grid.toRows)
private def box11135_0_gram11_left : Option (Grid 12) := box11135_0_gram11_leftRows.map Grid.ofRows
private theorem box11135_0_gram11_left_eq : splitChild? row11135Orientation.signs box11135_0_gram11_run0 0 0 3 6 (129351846868637) false = box11135_0_gram11_left := by decide +kernel

private def box11135_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_0_gram11_run0 0 0 3 6 (129351846868637) true).map Grid.toRows)
private def box11135_0_gram11_right : Option (Grid 12) := box11135_0_gram11_rightRows.map Grid.ofRows
private theorem box11135_0_gram11_right_eq : splitChild? row11135Orientation.signs box11135_0_gram11_run0 0 0 3 6 (129351846868637) true = box11135_0_gram11_right := by decide +kernel

private def box11135_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram11_left.bind (run row11135Orientation.signs 9 0xb432b398b9a7b4a7b2a59364ba637463a643))).map Grid.toRows)
private def box11135_0_gram12_run0 : Option (Grid 12) := box11135_0_gram12_run0Rows.map Grid.ofRows
private theorem box11135_0_gram12_run0_eq : (box11135_0_gram11_left.bind (run row11135Orientation.signs 9 0xb432b398b9a7b4a7b2a59364ba637463a643)) = box11135_0_gram12_run0 := by decide +kernel

private theorem box11135_0_gram12_run : box11135_0_gram11_left.bind (run row11135Orientation.signs 9 0xb432b398b9a7b4a7b2a59364ba637463a643) = box11135_0_gram12_run0 :=
  box11135_0_gram12_run0_eq

def box11135_0_gram12 : Tree 12 := .close 9 0xb432b398b9a7b4a7b2a59364ba637463a643
private theorem box11135_0_gram12_checked : box11135_0_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box11135_0_gram12_run (by decide +kernel)

private def box11135_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram11_right.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194b18372634263a24365b2ba729162b3423210b4a78496b265a2439243904365b2ba72b2618631742121303210b183908372632130b38693643264846342638163))).map Grid.toRows)
private def box11135_0_gram13_run0 : Option (Grid 12) := box11135_0_gram13_run0Rows.map Grid.ofRows
private theorem box11135_0_gram13_run0_eq : (box11135_0_gram11_right.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194b18372634263a24365b2ba729162b3423210b4a78496b265a2439243904365b2ba72b2618631742121303210b183908372632130b38693643264846342638163)) = box11135_0_gram13_run0 := by decide +kernel

private def box11135_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram13_run0.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194))).map Grid.toRows)
private def box11135_0_gram13_run32 : Option (Grid 12) := box11135_0_gram13_run32Rows.map Grid.ofRows
private theorem box11135_0_gram13_run32_eq : (box11135_0_gram13_run0.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194)) = box11135_0_gram13_run32 := by decide +kernel

private def box11135_0_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram13_run32.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba72))).map Grid.toRows)
private def box11135_0_gram13_run64 : Option (Grid 12) := box11135_0_gram13_run64Rows.map Grid.ofRows
private theorem box11135_0_gram13_run64_eq : (box11135_0_gram13_run32.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba72)) = box11135_0_gram13_run64 := by decide +kernel

private def box11135_0_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram13_run64.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b2618231))).map Grid.toRows)
private def box11135_0_gram13_run96 : Option (Grid 12) := box11135_0_gram13_run96Rows.map Grid.ofRows
private theorem box11135_0_gram13_run96_eq : (box11135_0_gram13_run64.bind (run row11135Orientation.signs 32 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b2618231)) = box11135_0_gram13_run96 := by decide +kernel

private def box11135_0_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram13_run96.bind (run row11135Orientation.signs 8 0xb084b054b4a354a384b254b240b2ba52))).map Grid.toRows)
private def box11135_0_gram13_run128 : Option (Grid 12) := box11135_0_gram13_run128Rows.map Grid.ofRows
private theorem box11135_0_gram13_run128_eq : (box11135_0_gram13_run96.bind (run row11135Orientation.signs 8 0xb084b054b4a354a384b254b240b2ba52)) = box11135_0_gram13_run128 := by decide +kernel

private theorem box11135_0_gram13_run : box11135_0_gram11_right.bind (run row11135Orientation.signs 136 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194b18372634263a24365b2ba729162b3423210b4a78496b265a2439243904365b2ba72b2618631742121303210b183908372632130b38693643264846342638163) = box11135_0_gram13_run128 :=
  run_from_eq row11135Orientation.signs 32 104 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194b18372634263a24365b2ba729162b3423210b4a78496b265a2439243904365b2ba72b2618631742121303210b183908372632130b38693643264846342638163 box11135_0_gram13_run0_eq (run_from_eq row11135Orientation.signs 32 72 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194 box11135_0_gram13_run32_eq (run_from_eq row11135Orientation.signs 32 40 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba72 box11135_0_gram13_run64_eq (run_from_eq row11135Orientation.signs 32 8 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b2618231 box11135_0_gram13_run96_eq (box11135_0_gram13_run128_eq))))

def box11135_0_gram13 : Tree 12 := .close 136 0xb084b054b4a354a384b254b240b2ba52b452b3425342b0425042b271b421849082402130b098b9a7b4a7b986a2b5b2a554a3b483b183a943ba729072ba52b152b052b3425342514250424032b26182318490b4a7a2b5b2a554a3b183726342638163b063a243924354a2ba7290725362ba52b3425342b2613210b4a7a2b5b2a56194b183b07342637063a24365b2ba729162ba52b3426032b261b4a7a2b5b483b183ba72ba52b342b26121303210b4a7a2b5b2656194b18365b2ba729162ba52b342b26174212130b4a7a2b5b2656194b18372634263a24365b2ba729162b3423210b4a78496b265a2439243904365b2ba72b2618631742121303210b183908372632130b38693643264846342638163
private theorem box11135_0_gram13_checked : box11135_0_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11135_0_gram13_run (by decide +kernel)

def box11135_0_gram11 : Tree 12 := .split 6 0x743282737263a24332404031 3 6 (129351846868637) box11135_0_gram12 box11135_0_gram13
private theorem box11135_0_gram11_checked : box11135_0_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box11135_0_gram11_run box11135_0_gram11_left_eq box11135_0_gram11_right_eq box11135_0_gram12_checked box11135_0_gram13_checked

private def box11135_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_0_gram14_run0 : Option (Grid 12) := box11135_0_gram14_run0Rows.map Grid.ofRows
private theorem box11135_0_gram14_run0_eq : (box11135_0_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_0_gram14_run0 := by decide +kernel

private theorem box11135_0_gram14_run : box11135_0_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_0_gram14_run0 :=
  box11135_0_gram14_run0_eq

def box11135_0_gram14 : Tree 12 := .close 3 0x432032644031
private theorem box11135_0_gram14_checked : box11135_0_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_0_gram14_run (by decide +kernel)

def box11135_0_gram10 : Tree 12 := .split 0 0x0 3 4 (42549102968269) box11135_0_gram11 box11135_0_gram14
private theorem box11135_0_gram10_checked : box11135_0_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box11135_0_gram10_run box11135_0_gram10_left_eq box11135_0_gram10_right_eq box11135_0_gram11_checked box11135_0_gram14_checked

private def box11135_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram9_right.bind (run row11135Orientation.signs 32 0xb05250424032b261324140314321423021303210b098b9a7b186b086b2658694326454a3ba93b0737063a94365b2536243629062534254326032b2619241324140314321423021308496b986b386639493643264b18360838463916381635362436232618631))).map Grid.toRows)
private def box11135_0_gram15_run0 : Option (Grid 12) := box11135_0_gram15_run0Rows.map Grid.ofRows
private theorem box11135_0_gram15_run0_eq : (box11135_0_gram9_right.bind (run row11135Orientation.signs 32 0xb05250424032b261324140314321423021303210b098b9a7b186b086b2658694326454a3ba93b0737063a94365b2536243629062534254326032b2619241324140314321423021308496b986b386639493643264b18360838463916381635362436232618631)) = box11135_0_gram15_run0 := by decide +kernel

private def box11135_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram15_run0.bind (run row11135Orientation.signs 19 0xb05250424032b261324140314321423021303210b098b9a7b186b086b2658694326454a3ba93))).map Grid.toRows)
private def box11135_0_gram15_run32 : Option (Grid 12) := box11135_0_gram15_run32Rows.map Grid.ofRows
private theorem box11135_0_gram15_run32_eq : (box11135_0_gram15_run0.bind (run row11135Orientation.signs 19 0xb05250424032b261324140314321423021303210b098b9a7b186b086b2658694326454a3ba93)) = box11135_0_gram15_run32 := by decide +kernel

private theorem box11135_0_gram15_run : box11135_0_gram9_right.bind (run row11135Orientation.signs 51 0xb05250424032b261324140314321423021303210b098b9a7b186b086b2658694326454a3ba93b0737063a94365b2536243629062534254326032b2619241324140314321423021308496b986b386639493643264b18360838463916381635362436232618631) = box11135_0_gram15_run32 :=
  run_from_eq row11135Orientation.signs 32 19 0xb05250424032b261324140314321423021303210b098b9a7b186b086b2658694326454a3ba93b0737063a94365b2536243629062534254326032b2619241324140314321423021308496b986b386639493643264b18360838463916381635362436232618631 box11135_0_gram15_run0_eq (box11135_0_gram15_run32_eq)

def box11135_0_gram15 : Tree 12 := .close 51 0xb05250424032b261324140314321423021303210b098b9a7b186b086b2658694326454a3ba93b0737063a94365b2536243629062534254326032b2619241324140314321423021308496b986b386639493643264b18360838463916381635362436232618631
private theorem box11135_0_gram15_checked : box11135_0_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box11135_0_gram15_run (by decide +kernel)

def box11135_0_gram9 : Tree 12 := .split 2 0x32404031 3 6 (147382991904808) box11135_0_gram10 box11135_0_gram15
private theorem box11135_0_gram9_checked : box11135_0_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box11135_0_gram9_run box11135_0_gram9_left_eq box11135_0_gram9_right_eq box11135_0_gram10_checked box11135_0_gram15_checked

private def box11135_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_0_gram8_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_0_gram16_run0 : Option (Grid 12) := box11135_0_gram16_run0Rows.map Grid.ofRows
private theorem box11135_0_gram16_run0_eq : (box11135_0_gram8_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_0_gram16_run0 := by decide +kernel

private theorem box11135_0_gram16_run : box11135_0_gram8_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_0_gram16_run0 :=
  box11135_0_gram16_run0_eq

def box11135_0_gram16 : Tree 12 := .close 2 0x31203264
private theorem box11135_0_gram16_checked : box11135_0_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11135_0_gram16_run (by decide +kernel)

def box11135_0_gram8 : Tree 12 := .split 2 0xb3864362 3 4 (71488327862629) box11135_0_gram9 box11135_0_gram16
private theorem box11135_0_gram8_checked : box11135_0_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_0_gram8_run box11135_0_gram8_left_eq box11135_0_gram8_right_eq box11135_0_gram9_checked box11135_0_gram16_checked

def box11135_0_gram0 : Tree 12 := .split 4 0x321065b22140b265 3 6 (111320701832466) box11135_0_gram1 box11135_0_gram8
private theorem box11135_0_gram0_checked : box11135_0_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_0_start = true :=
  Tree.checkToFrom_split_eq box11135_0_gram0_run box11135_0_gram0_left_eq box11135_0_gram0_right_eq box11135_0_gram1_checked box11135_0_gram8_checked

def box11135_0 : CoherenceTree 12 := .box box11135_0_gram0

theorem box11135_0_checked : box11135_0.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11135_0_gram0)
    box11135_0_start_eq box11135_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
