module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

/-! # Gram checks for row 27136 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_13_gram1_run : box27136_13_gram0_left.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram0_left :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram0_left

private def box27136_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram0_left 0 0 4 7 (-114480647140241) false).map Grid.toRows)
private def box27136_13_gram1_left : Option (Grid 12) := box27136_13_gram1_leftRows.map Grid.ofRows
private theorem box27136_13_gram1_left_eq : splitChild? row27136Orientation.signs box27136_13_gram0_left 0 0 4 7 (-114480647140241) false = box27136_13_gram1_left := by decide +kernel

private def box27136_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram0_left 0 0 4 7 (-114480647140241) true).map Grid.toRows)
private def box27136_13_gram1_right : Option (Grid 12) := box27136_13_gram1_rightRows.map Grid.ofRows
private theorem box27136_13_gram1_right_eq : splitChild? row27136Orientation.signs box27136_13_gram0_left 0 0 4 7 (-114480647140241) true = box27136_13_gram1_right := by decide +kernel

private def box27136_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram1_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_13_gram2_run0 : Option (Grid 12) := box27136_13_gram2_run0Rows.map Grid.ofRows
private theorem box27136_13_gram2_run0_eq : (box27136_13_gram1_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_13_gram2_run0 := by decide +kernel

private theorem box27136_13_gram2_run : box27136_13_gram1_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_13_gram2_run0 :=
  box27136_13_gram2_run0_eq

def box27136_13_gram2 : Tree 12 := .close 1 0x97a4
private theorem box27136_13_gram2_checked : box27136_13_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram2_run (by decide +kernel)

private theorem box27136_13_gram3_run : box27136_13_gram1_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram1_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram1_right

private def box27136_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram1_right 0 0 3 7 (76002818065444) false).map Grid.toRows)
private def box27136_13_gram3_left : Option (Grid 12) := box27136_13_gram3_leftRows.map Grid.ofRows
private theorem box27136_13_gram3_left_eq : splitChild? row27136Orientation.signs box27136_13_gram1_right 0 0 3 7 (76002818065444) false = box27136_13_gram3_left := by decide +kernel

private def box27136_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram1_right 0 0 3 7 (76002818065444) true).map Grid.toRows)
private def box27136_13_gram3_right : Option (Grid 12) := box27136_13_gram3_rightRows.map Grid.ofRows
private theorem box27136_13_gram3_right_eq : splitChild? row27136Orientation.signs box27136_13_gram1_right 0 0 3 7 (76002818065444) true = box27136_13_gram3_right := by decide +kernel

private def box27136_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183))).map Grid.toRows)
private def box27136_13_gram4_run0 : Option (Grid 12) := box27136_13_gram4_run0Rows.map Grid.ofRows
private theorem box27136_13_gram4_run0_eq : (box27136_13_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183)) = box27136_13_gram4_run0 := by decide +kernel

private theorem box27136_13_gram4_run : box27136_13_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183) = box27136_13_gram4_run0 :=
  box27136_13_gram4_run0_eq

private def box27136_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram4_run0 0 0 4 7 (-71081469621285) false).map Grid.toRows)
private def box27136_13_gram4_left : Option (Grid 12) := box27136_13_gram4_leftRows.map Grid.ofRows
private theorem box27136_13_gram4_left_eq : splitChild? row27136Orientation.signs box27136_13_gram4_run0 0 0 4 7 (-71081469621285) false = box27136_13_gram4_left := by decide +kernel

private def box27136_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram4_run0 0 0 4 7 (-71081469621285) true).map Grid.toRows)
private def box27136_13_gram4_right : Option (Grid 12) := box27136_13_gram4_rightRows.map Grid.ofRows
private theorem box27136_13_gram4_right_eq : splitChild? row27136Orientation.signs box27136_13_gram4_run0 0 0 4 7 (-71081469621285) true = box27136_13_gram4_right := by decide +kernel

private def box27136_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram4_left.bind (run row27136Orientation.signs 3 0x97a4a97397a4))).map Grid.toRows)
private def box27136_13_gram5_run0 : Option (Grid 12) := box27136_13_gram5_run0Rows.map Grid.ofRows
private theorem box27136_13_gram5_run0_eq : (box27136_13_gram4_left.bind (run row27136Orientation.signs 3 0x97a4a97397a4)) = box27136_13_gram5_run0 := by decide +kernel

private theorem box27136_13_gram5_run : box27136_13_gram4_left.bind (run row27136Orientation.signs 3 0x97a4a97397a4) = box27136_13_gram5_run0 :=
  box27136_13_gram5_run0_eq

def box27136_13_gram5 : Tree 12 := .close 3 0x97a4a97397a4
private theorem box27136_13_gram5_checked : box27136_13_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram5_run (by decide +kernel)

private def box27136_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram4_right.bind (run row27136Orientation.signs 10 0x7320321021979783714370437041739893747143))).map Grid.toRows)
private def box27136_13_gram6_run0 : Option (Grid 12) := box27136_13_gram6_run0Rows.map Grid.ofRows
private theorem box27136_13_gram6_run0_eq : (box27136_13_gram4_right.bind (run row27136Orientation.signs 10 0x7320321021979783714370437041739893747143)) = box27136_13_gram6_run0 := by decide +kernel

private theorem box27136_13_gram6_run : box27136_13_gram4_right.bind (run row27136Orientation.signs 10 0x7320321021979783714370437041739893747143) = box27136_13_gram6_run0 :=
  box27136_13_gram6_run0_eq

def box27136_13_gram6 : Tree 12 := .close 10 0x7320321021979783714370437041739893747143
private theorem box27136_13_gram6_checked : box27136_13_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram6_run (by decide +kernel)

def box27136_13_gram4 : Tree 12 := .split 3 0xa97393877183 4 7 (-71081469621285) box27136_13_gram5 box27136_13_gram6
private theorem box27136_13_gram4_checked : box27136_13_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram4_run box27136_13_gram4_left_eq box27136_13_gram4_right_eq box27136_13_gram5_checked box27136_13_gram6_checked

private theorem box27136_13_gram7_run : box27136_13_gram3_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram3_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram3_right

private def box27136_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram3_right 0 0 4 7 (-71081469621285) false).map Grid.toRows)
private def box27136_13_gram7_left : Option (Grid 12) := box27136_13_gram7_leftRows.map Grid.ofRows
private theorem box27136_13_gram7_left_eq : splitChild? row27136Orientation.signs box27136_13_gram3_right 0 0 4 7 (-71081469621285) false = box27136_13_gram7_left := by decide +kernel

private def box27136_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram3_right 0 0 4 7 (-71081469621285) true).map Grid.toRows)
private def box27136_13_gram7_right : Option (Grid 12) := box27136_13_gram7_rightRows.map Grid.ofRows
private theorem box27136_13_gram7_right_eq : splitChild? row27136Orientation.signs box27136_13_gram3_right 0 0 4 7 (-71081469621285) true = box27136_13_gram7_right := by decide +kernel

private def box27136_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram7_left.bind (run row27136Orientation.signs 4 0x7094904371949374))).map Grid.toRows)
private def box27136_13_gram8_run0 : Option (Grid 12) := box27136_13_gram8_run0Rows.map Grid.ofRows
private theorem box27136_13_gram8_run0_eq : (box27136_13_gram7_left.bind (run row27136Orientation.signs 4 0x7094904371949374)) = box27136_13_gram8_run0 := by decide +kernel

private theorem box27136_13_gram8_run : box27136_13_gram7_left.bind (run row27136Orientation.signs 4 0x7094904371949374) = box27136_13_gram8_run0 :=
  box27136_13_gram8_run0_eq

private def box27136_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram8_run0 0 0 3 7 (98162346027132) false).map Grid.toRows)
private def box27136_13_gram8_left : Option (Grid 12) := box27136_13_gram8_leftRows.map Grid.ofRows
private theorem box27136_13_gram8_left_eq : splitChild? row27136Orientation.signs box27136_13_gram8_run0 0 0 3 7 (98162346027132) false = box27136_13_gram8_left := by decide +kernel

private def box27136_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram8_run0 0 0 3 7 (98162346027132) true).map Grid.toRows)
private def box27136_13_gram8_right : Option (Grid 12) := box27136_13_gram8_rightRows.map Grid.ofRows
private theorem box27136_13_gram8_right_eq : splitChild? row27136Orientation.signs box27136_13_gram8_run0 0 0 3 7 (98162346027132) true = box27136_13_gram8_right := by decide +kernel

private def box27136_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram8_left.bind (run row27136Orientation.signs 1 0xb973))).map Grid.toRows)
private def box27136_13_gram9_run0 : Option (Grid 12) := box27136_13_gram9_run0Rows.map Grid.ofRows
private theorem box27136_13_gram9_run0_eq : (box27136_13_gram8_left.bind (run row27136Orientation.signs 1 0xb973)) = box27136_13_gram9_run0 := by decide +kernel

private theorem box27136_13_gram9_run : box27136_13_gram8_left.bind (run row27136Orientation.signs 1 0xb973) = box27136_13_gram9_run0 :=
  box27136_13_gram9_run0_eq

private def box27136_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram9_run0 0 0 4 7 (-92781058380763) false).map Grid.toRows)
private def box27136_13_gram9_left : Option (Grid 12) := box27136_13_gram9_leftRows.map Grid.ofRows
private theorem box27136_13_gram9_left_eq : splitChild? row27136Orientation.signs box27136_13_gram9_run0 0 0 4 7 (-92781058380763) false = box27136_13_gram9_left := by decide +kernel

private def box27136_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram9_run0 0 0 4 7 (-92781058380763) true).map Grid.toRows)
private def box27136_13_gram9_right : Option (Grid 12) := box27136_13_gram9_rightRows.map Grid.ofRows
private theorem box27136_13_gram9_right_eq : splitChild? row27136Orientation.signs box27136_13_gram9_run0 0 0 4 7 (-92781058380763) true = box27136_13_gram9_right := by decide +kernel

private def box27136_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram9_left.bind (run row27136Orientation.signs 17 0xba98a897b9a397a3a973ba53ba51b19893a7a397a19797a471a4a1947194a9749374))).map Grid.toRows)
private def box27136_13_gram10_run0 : Option (Grid 12) := box27136_13_gram10_run0Rows.map Grid.ofRows
private theorem box27136_13_gram10_run0_eq : (box27136_13_gram9_left.bind (run row27136Orientation.signs 17 0xba98a897b9a397a3a973ba53ba51b19893a7a397a19797a471a4a1947194a9749374)) = box27136_13_gram10_run0 := by decide +kernel

private theorem box27136_13_gram10_run : box27136_13_gram9_left.bind (run row27136Orientation.signs 17 0xba98a897b9a397a3a973ba53ba51b19893a7a397a19797a471a4a1947194a9749374) = box27136_13_gram10_run0 :=
  box27136_13_gram10_run0_eq

def box27136_13_gram10 : Tree 12 := .close 17 0xba98a897b9a397a3a973ba53ba51b19893a7a397a19797a471a4a1947194a9749374
private theorem box27136_13_gram10_checked : box27136_13_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram10_run (by decide +kernel)

private def box27136_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram9_right.bind (run row27136Orientation.signs 5 0x4173714371a4a194a974))).map Grid.toRows)
private def box27136_13_gram11_run0 : Option (Grid 12) := box27136_13_gram11_run0Rows.map Grid.ofRows
private theorem box27136_13_gram11_run0_eq : (box27136_13_gram9_right.bind (run row27136Orientation.signs 5 0x4173714371a4a194a974)) = box27136_13_gram11_run0 := by decide +kernel

private theorem box27136_13_gram11_run : box27136_13_gram9_right.bind (run row27136Orientation.signs 5 0x4173714371a4a194a974) = box27136_13_gram11_run0 :=
  box27136_13_gram11_run0_eq

def box27136_13_gram11 : Tree 12 := .close 5 0x4173714371a4a194a974
private theorem box27136_13_gram11_checked : box27136_13_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram11_run (by decide +kernel)

def box27136_13_gram9 : Tree 12 := .split 1 0xb973 4 7 (-92781058380763) box27136_13_gram10 box27136_13_gram11
private theorem box27136_13_gram9_checked : box27136_13_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram9_run box27136_13_gram9_left_eq box27136_13_gram9_right_eq box27136_13_gram10_checked box27136_13_gram11_checked

private theorem box27136_13_gram12_run : box27136_13_gram8_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram8_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram8_right

private def box27136_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram8_right 0 0 4 7 (-92781058380763) false).map Grid.toRows)
private def box27136_13_gram12_left : Option (Grid 12) := box27136_13_gram12_leftRows.map Grid.ofRows
private theorem box27136_13_gram12_left_eq : splitChild? row27136Orientation.signs box27136_13_gram8_right 0 0 4 7 (-92781058380763) false = box27136_13_gram12_left := by decide +kernel

private def box27136_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram8_right 0 0 4 7 (-92781058380763) true).map Grid.toRows)
private def box27136_13_gram12_right : Option (Grid 12) := box27136_13_gram12_rightRows.map Grid.ofRows
private theorem box27136_13_gram12_right_eq : splitChild? row27136Orientation.signs box27136_13_gram8_right 0 0 4 7 (-92781058380763) true = box27136_13_gram12_right := by decide +kernel

private def box27136_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram12_left.bind (run row27136Orientation.signs 32 0x732032baa29792b6b296b9a3b2a3ba539271ba5121903270a340b198a2979276b1a570a4a9749174a074b97376929271a0412190a19797a471a4a19471947094a974937490747043))).map Grid.toRows)
private def box27136_13_gram13_run0 : Option (Grid 12) := box27136_13_gram13_run0Rows.map Grid.ofRows
private theorem box27136_13_gram13_run0_eq : (box27136_13_gram12_left.bind (run row27136Orientation.signs 32 0x732032baa29792b6b296b9a3b2a3ba539271ba5121903270a340b198a2979276b1a570a4a9749174a074b97376929271a0412190a19797a471a4a19471947094a974937490747043)) = box27136_13_gram13_run0 := by decide +kernel

private def box27136_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram13_run0.bind (run row27136Orientation.signs 4 0x732032baa29792b6))).map Grid.toRows)
private def box27136_13_gram13_run32 : Option (Grid 12) := box27136_13_gram13_run32Rows.map Grid.ofRows
private theorem box27136_13_gram13_run32_eq : (box27136_13_gram13_run0.bind (run row27136Orientation.signs 4 0x732032baa29792b6)) = box27136_13_gram13_run32 := by decide +kernel

private theorem box27136_13_gram13_run : box27136_13_gram12_left.bind (run row27136Orientation.signs 36 0x732032baa29792b6b296b9a3b2a3ba539271ba5121903270a340b198a2979276b1a570a4a9749174a074b97376929271a0412190a19797a471a4a19471947094a974937490747043) = box27136_13_gram13_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0x732032baa29792b6b296b9a3b2a3ba539271ba5121903270a340b198a2979276b1a570a4a9749174a074b97376929271a0412190a19797a471a4a19471947094a974937490747043 box27136_13_gram13_run0_eq (box27136_13_gram13_run32_eq)

def box27136_13_gram13 : Tree 12 := .close 36 0x732032baa29792b6b296b9a3b2a3ba539271ba5121903270a340b198a2979276b1a570a4a9749174a074b97376929271a0412190a19797a471a4a19471947094a974937490747043
private theorem box27136_13_gram13_checked : box27136_13_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram13_run (by decide +kernel)

private def box27136_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram12_right.bind (run row27136Orientation.signs 7 0x70a4a041b1a5a17471a4a194a974))).map Grid.toRows)
private def box27136_13_gram14_run0 : Option (Grid 12) := box27136_13_gram14_run0Rows.map Grid.ofRows
private theorem box27136_13_gram14_run0_eq : (box27136_13_gram12_right.bind (run row27136Orientation.signs 7 0x70a4a041b1a5a17471a4a194a974)) = box27136_13_gram14_run0 := by decide +kernel

private theorem box27136_13_gram14_run : box27136_13_gram12_right.bind (run row27136Orientation.signs 7 0x70a4a041b1a5a17471a4a194a974) = box27136_13_gram14_run0 :=
  box27136_13_gram14_run0_eq

private def box27136_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram14_run0 0 0 3 7 (109242110007976) false).map Grid.toRows)
private def box27136_13_gram14_left : Option (Grid 12) := box27136_13_gram14_leftRows.map Grid.ofRows
private theorem box27136_13_gram14_left_eq : splitChild? row27136Orientation.signs box27136_13_gram14_run0 0 0 3 7 (109242110007976) false = box27136_13_gram14_left := by decide +kernel

private def box27136_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram14_run0 0 0 3 7 (109242110007976) true).map Grid.toRows)
private def box27136_13_gram14_right : Option (Grid 12) := box27136_13_gram14_rightRows.map Grid.ofRows
private theorem box27136_13_gram14_right_eq : splitChild? row27136Orientation.signs box27136_13_gram14_run0 0 0 3 7 (109242110007976) true = box27136_13_gram14_right := by decide +kernel

private def box27136_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram14_left.bind (run row27136Orientation.signs 10 0xb073b4a7b7a3b0a3ba53ba51b051b198b783b973))).map Grid.toRows)
private def box27136_13_gram15_run0 : Option (Grid 12) := box27136_13_gram15_run0Rows.map Grid.ofRows
private theorem box27136_13_gram15_run0_eq : (box27136_13_gram14_left.bind (run row27136Orientation.signs 10 0xb073b4a7b7a3b0a3ba53ba51b051b198b783b973)) = box27136_13_gram15_run0 := by decide +kernel

private theorem box27136_13_gram15_run : box27136_13_gram14_left.bind (run row27136Orientation.signs 10 0xb073b4a7b7a3b0a3ba53ba51b051b198b783b973) = box27136_13_gram15_run0 :=
  box27136_13_gram15_run0_eq

private def box27136_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram15_run0 0 0 4 7 (-81931264001024) false).map Grid.toRows)
private def box27136_13_gram15_left : Option (Grid 12) := box27136_13_gram15_leftRows.map Grid.ofRows
private theorem box27136_13_gram15_left_eq : splitChild? row27136Orientation.signs box27136_13_gram15_run0 0 0 4 7 (-81931264001024) false = box27136_13_gram15_left := by decide +kernel

private def box27136_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram15_run0 0 0 4 7 (-81931264001024) true).map Grid.toRows)
private def box27136_13_gram15_right : Option (Grid 12) := box27136_13_gram15_rightRows.map Grid.ofRows
private theorem box27136_13_gram15_right_eq : splitChild? row27136Orientation.signs box27136_13_gram15_run0 0 0 4 7 (-81931264001024) true = box27136_13_gram15_right := by decide +kernel

private def box27136_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram15_left.bind (run row27136Orientation.signs 31 0xb8a9a9b8b9a8ba98a8b7ba87ba73a973a891a3419341b740b7a9b0a970a4a974a1749174a074907481737041b9a0b4a097a471a471947094a974a0749074))).map Grid.toRows)
private def box27136_13_gram16_run0 : Option (Grid 12) := box27136_13_gram16_run0Rows.map Grid.ofRows
private theorem box27136_13_gram16_run0_eq : (box27136_13_gram15_left.bind (run row27136Orientation.signs 31 0xb8a9a9b8b9a8ba98a8b7ba87ba73a973a891a3419341b740b7a9b0a970a4a974a1749174a074907481737041b9a0b4a097a471a471947094a974a0749074)) = box27136_13_gram16_run0 := by decide +kernel

private theorem box27136_13_gram16_run : box27136_13_gram15_left.bind (run row27136Orientation.signs 31 0xb8a9a9b8b9a8ba98a8b7ba87ba73a973a891a3419341b740b7a9b0a970a4a974a1749174a074907481737041b9a0b4a097a471a471947094a974a0749074) = box27136_13_gram16_run0 :=
  box27136_13_gram16_run0_eq

def box27136_13_gram16 : Tree 12 := .close 31 0xb8a9a9b8b9a8ba98a8b7ba87ba73a973a891a3419341b740b7a9b0a970a4a974a1749174a074907481737041b9a0b4a097a471a471947094a974a0749074
private theorem box27136_13_gram16_checked : box27136_13_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram16_run (by decide +kernel)

private def box27136_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram15_right.bind (run row27136Orientation.signs 4 0x40a770a4a0747043))).map Grid.toRows)
private def box27136_13_gram17_run0 : Option (Grid 12) := box27136_13_gram17_run0Rows.map Grid.ofRows
private theorem box27136_13_gram17_run0_eq : (box27136_13_gram15_right.bind (run row27136Orientation.signs 4 0x40a770a4a0747043)) = box27136_13_gram17_run0 := by decide +kernel

private theorem box27136_13_gram17_run : box27136_13_gram15_right.bind (run row27136Orientation.signs 4 0x40a770a4a0747043) = box27136_13_gram17_run0 :=
  box27136_13_gram17_run0_eq

def box27136_13_gram17 : Tree 12 := .close 4 0x40a770a4a0747043
private theorem box27136_13_gram17_checked : box27136_13_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram17_run (by decide +kernel)

def box27136_13_gram15 : Tree 12 := .split 10 0xb073b4a7b7a3b0a3ba53ba51b051b198b783b973 4 7 (-81931264001024) box27136_13_gram16 box27136_13_gram17
private theorem box27136_13_gram15_checked : box27136_13_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram15_run box27136_13_gram15_left_eq box27136_13_gram15_right_eq box27136_13_gram16_checked box27136_13_gram17_checked

private def box27136_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram14_right.bind (run row27136Orientation.signs 5 0xb051b198b9739374b783))).map Grid.toRows)
private def box27136_13_gram18_run0 : Option (Grid 12) := box27136_13_gram18_run0Rows.map Grid.ofRows
private theorem box27136_13_gram18_run0_eq : (box27136_13_gram14_right.bind (run row27136Orientation.signs 5 0xb051b198b9739374b783)) = box27136_13_gram18_run0 := by decide +kernel

private theorem box27136_13_gram18_run : box27136_13_gram14_right.bind (run row27136Orientation.signs 5 0xb051b198b9739374b783) = box27136_13_gram18_run0 :=
  box27136_13_gram18_run0_eq

private def box27136_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram18_run0 0 0 4 7 (-81931264001024) false).map Grid.toRows)
private def box27136_13_gram18_left : Option (Grid 12) := box27136_13_gram18_leftRows.map Grid.ofRows
private theorem box27136_13_gram18_left_eq : splitChild? row27136Orientation.signs box27136_13_gram18_run0 0 0 4 7 (-81931264001024) false = box27136_13_gram18_left := by decide +kernel

private def box27136_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram18_run0 0 0 4 7 (-81931264001024) true).map Grid.toRows)
private def box27136_13_gram18_right : Option (Grid 12) := box27136_13_gram18_rightRows.map Grid.ofRows
private theorem box27136_13_gram18_right_eq : splitChild? row27136Orientation.signs box27136_13_gram18_run0 0 0 4 7 (-81931264001024) true = box27136_13_gram18_right := by decide +kernel

private def box27136_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram18_left.bind (run row27136Orientation.signs 32 0xa1b5ba74b4a0b740b0a9b498b198b084ba538491b4a0b498b398b084ba5381438491a341b9a0b4a0b498a974a1749174a074b9a3b0a38173b073ba53904380438491ba5197a471a4719470949374a174917484737043))).map Grid.toRows)
private def box27136_13_gram19_run0 : Option (Grid 12) := box27136_13_gram19_run0Rows.map Grid.ofRows
private theorem box27136_13_gram19_run0_eq : (box27136_13_gram18_left.bind (run row27136Orientation.signs 32 0xa1b5ba74b4a0b740b0a9b498b198b084ba538491b4a0b498b398b084ba5381438491a341b9a0b4a0b498a974a1749174a074b9a3b0a38173b073ba53904380438491ba5197a471a4719470949374a174917484737043)) = box27136_13_gram19_run0 := by decide +kernel

private def box27136_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram19_run0.bind (run row27136Orientation.signs 11 0xa1b5ba74b4a0b740b0a9b498b198b084ba538491b4a0))).map Grid.toRows)
private def box27136_13_gram19_run32 : Option (Grid 12) := box27136_13_gram19_run32Rows.map Grid.ofRows
private theorem box27136_13_gram19_run32_eq : (box27136_13_gram19_run0.bind (run row27136Orientation.signs 11 0xa1b5ba74b4a0b740b0a9b498b198b084ba538491b4a0)) = box27136_13_gram19_run32 := by decide +kernel

private theorem box27136_13_gram19_run : box27136_13_gram18_left.bind (run row27136Orientation.signs 43 0xa1b5ba74b4a0b740b0a9b498b198b084ba538491b4a0b498b398b084ba5381438491a341b9a0b4a0b498a974a1749174a074b9a3b0a38173b073ba53904380438491ba5197a471a4719470949374a174917484737043) = box27136_13_gram19_run32 :=
  run_from_eq row27136Orientation.signs 32 11 0xa1b5ba74b4a0b740b0a9b498b198b084ba538491b4a0b498b398b084ba5381438491a341b9a0b4a0b498a974a1749174a074b9a3b0a38173b073ba53904380438491ba5197a471a4719470949374a174917484737043 box27136_13_gram19_run0_eq (box27136_13_gram19_run32_eq)

def box27136_13_gram19 : Tree 12 := .close 43 0xa1b5ba74b4a0b740b0a9b498b198b084ba538491b4a0b498b398b084ba5381438491a341b9a0b4a0b498a974a1749174a074b9a3b0a38173b073ba53904380438491ba5197a471a4719470949374a174917484737043
private theorem box27136_13_gram19_checked : box27136_13_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram19_run (by decide +kernel)

private def box27136_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram18_right.bind (run row27136Orientation.signs 8 0x9074b9a3b0a3ba53ba5171a4a974a174))).map Grid.toRows)
private def box27136_13_gram20_run0 : Option (Grid 12) := box27136_13_gram20_run0Rows.map Grid.ofRows
private theorem box27136_13_gram20_run0_eq : (box27136_13_gram18_right.bind (run row27136Orientation.signs 8 0x9074b9a3b0a3ba53ba5171a4a974a174)) = box27136_13_gram20_run0 := by decide +kernel

private theorem box27136_13_gram20_run : box27136_13_gram18_right.bind (run row27136Orientation.signs 8 0x9074b9a3b0a3ba53ba5171a4a974a174) = box27136_13_gram20_run0 :=
  box27136_13_gram20_run0_eq

private def box27136_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram20_run0 0 0 3 7 (114781991998398) false).map Grid.toRows)
private def box27136_13_gram20_left : Option (Grid 12) := box27136_13_gram20_leftRows.map Grid.ofRows
private theorem box27136_13_gram20_left_eq : splitChild? row27136Orientation.signs box27136_13_gram20_run0 0 0 3 7 (114781991998398) false = box27136_13_gram20_left := by decide +kernel

private def box27136_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram20_run0 0 0 3 7 (114781991998398) true).map Grid.toRows)
private def box27136_13_gram20_right : Option (Grid 12) := box27136_13_gram20_rightRows.map Grid.ofRows
private theorem box27136_13_gram20_right_eq : splitChild? row27136Orientation.signs box27136_13_gram20_run0 0 0 3 7 (114781991998398) true = box27136_13_gram20_right := by decide +kernel

private def box27136_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram20_left.bind (run row27136Orientation.signs 31 0xb498b4a7ba97ba87b7a4b7a3b4a384739781b4718471ba51b9a0b7a0b4a0a840a340b0a9b498b198b1a570a4a174a074b78384738173b073807371437043))).map Grid.toRows)
private def box27136_13_gram21_run0 : Option (Grid 12) := box27136_13_gram21_run0Rows.map Grid.ofRows
private theorem box27136_13_gram21_run0_eq : (box27136_13_gram20_left.bind (run row27136Orientation.signs 31 0xb498b4a7ba97ba87b7a4b7a3b4a384739781b4718471ba51b9a0b7a0b4a0a840a340b0a9b498b198b1a570a4a174a074b78384738173b073807371437043)) = box27136_13_gram21_run0 := by decide +kernel

private theorem box27136_13_gram21_run : box27136_13_gram20_left.bind (run row27136Orientation.signs 31 0xb498b4a7ba97ba87b7a4b7a3b4a384739781b4718471ba51b9a0b7a0b4a0a840a340b0a9b498b198b1a570a4a174a074b78384738173b073807371437043) = box27136_13_gram21_run0 :=
  box27136_13_gram21_run0_eq

def box27136_13_gram21 : Tree 12 := .close 31 0xb498b4a7ba97ba87b7a4b7a3b4a384739781b4718471ba51b9a0b7a0b4a0a840a340b0a9b498b198b1a570a4a174a074b78384738173b073807371437043
private theorem box27136_13_gram21_checked : box27136_13_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram21_run (by decide +kernel)

private def box27136_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram20_right.bind (run row27136Orientation.signs 4 0xb498849184738173))).map Grid.toRows)
private def box27136_13_gram22_run0 : Option (Grid 12) := box27136_13_gram22_run0Rows.map Grid.ofRows
private theorem box27136_13_gram22_run0_eq : (box27136_13_gram20_right.bind (run row27136Orientation.signs 4 0xb498849184738173)) = box27136_13_gram22_run0 := by decide +kernel

private theorem box27136_13_gram22_run : box27136_13_gram20_right.bind (run row27136Orientation.signs 4 0xb498849184738173) = box27136_13_gram22_run0 :=
  box27136_13_gram22_run0_eq

private def box27136_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram22_run0 0 0 4 7 (-76506366811155) false).map Grid.toRows)
private def box27136_13_gram22_left : Option (Grid 12) := box27136_13_gram22_leftRows.map Grid.ofRows
private theorem box27136_13_gram22_left_eq : splitChild? row27136Orientation.signs box27136_13_gram22_run0 0 0 4 7 (-76506366811155) false = box27136_13_gram22_left := by decide +kernel

private def box27136_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram22_run0 0 0 4 7 (-76506366811155) true).map Grid.toRows)
private def box27136_13_gram22_right : Option (Grid 12) := box27136_13_gram22_rightRows.map Grid.ofRows
private theorem box27136_13_gram22_right_eq : splitChild? row27136Orientation.signs box27136_13_gram22_run0 0 0 4 7 (-76506366811155) true = box27136_13_gram22_right := by decide +kernel

private def box27136_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram22_left.bind (run row27136Orientation.signs 31 0xb1a5ba74b783b740b0a9b398b4a7ba97ba53b9a0b740b0a9b4988491a341b4a0b198a974a1749174a0749783817371a471947094937490748473b0737043))).map Grid.toRows)
private def box27136_13_gram23_run0 : Option (Grid 12) := box27136_13_gram23_run0Rows.map Grid.ofRows
private theorem box27136_13_gram23_run0_eq : (box27136_13_gram22_left.bind (run row27136Orientation.signs 31 0xb1a5ba74b783b740b0a9b398b4a7ba97ba53b9a0b740b0a9b4988491a341b4a0b198a974a1749174a0749783817371a471947094937490748473b0737043)) = box27136_13_gram23_run0 := by decide +kernel

private theorem box27136_13_gram23_run : box27136_13_gram22_left.bind (run row27136Orientation.signs 31 0xb1a5ba74b783b740b0a9b398b4a7ba97ba53b9a0b740b0a9b4988491a341b4a0b198a974a1749174a0749783817371a471947094937490748473b0737043) = box27136_13_gram23_run0 :=
  box27136_13_gram23_run0_eq

def box27136_13_gram23 : Tree 12 := .close 31 0xb1a5ba74b783b740b0a9b398b4a7ba97ba53b9a0b740b0a9b4988491a341b4a0b198a974a1749174a0749783817371a471947094937490748473b0737043
private theorem box27136_13_gram23_checked : box27136_13_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram23_run (by decide +kernel)

private def box27136_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram22_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a3ba81b781ba51b7a0b4a0a840a340b0a9b198b1a570a4a974a1749174a0748173807371437043))).map Grid.toRows)
private def box27136_13_gram24_run0 : Option (Grid 12) := box27136_13_gram24_run0Rows.map Grid.ofRows
private theorem box27136_13_gram24_run0_eq : (box27136_13_gram22_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a3ba81b781ba51b7a0b4a0a840a340b0a9b198b1a570a4a974a1749174a0748173807371437043)) = box27136_13_gram24_run0 := by decide +kernel

private theorem box27136_13_gram24_run : box27136_13_gram22_right.bind (run row27136Orientation.signs 22 0xb1a5ba74b4a3ba81b781ba51b7a0b4a0a840a340b0a9b198b1a570a4a974a1749174a0748173807371437043) = box27136_13_gram24_run0 :=
  box27136_13_gram24_run0_eq

def box27136_13_gram24 : Tree 12 := .close 22 0xb1a5ba74b4a3ba81b781ba51b7a0b4a0a840a340b0a9b198b1a570a4a974a1749174a0748173807371437043
private theorem box27136_13_gram24_checked : box27136_13_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram24_run (by decide +kernel)

def box27136_13_gram22 : Tree 12 := .split 4 0xb498849184738173 4 7 (-76506366811155) box27136_13_gram23 box27136_13_gram24
private theorem box27136_13_gram22_checked : box27136_13_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram22_run box27136_13_gram22_left_eq box27136_13_gram22_right_eq box27136_13_gram23_checked box27136_13_gram24_checked

def box27136_13_gram20 : Tree 12 := .split 8 0x9074b9a3b0a3ba53ba5171a4a974a174 3 7 (114781991998398) box27136_13_gram21 box27136_13_gram22
private theorem box27136_13_gram20_checked : box27136_13_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram20_run box27136_13_gram20_left_eq box27136_13_gram20_right_eq box27136_13_gram21_checked box27136_13_gram22_checked

def box27136_13_gram18 : Tree 12 := .split 5 0xb051b198b9739374b783 4 7 (-81931264001024) box27136_13_gram19 box27136_13_gram20
private theorem box27136_13_gram18_checked : box27136_13_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram18_run box27136_13_gram18_left_eq box27136_13_gram18_right_eq box27136_13_gram19_checked box27136_13_gram20_checked

def box27136_13_gram14 : Tree 12 := .split 7 0x70a4a041b1a5a17471a4a194a974 3 7 (109242110007976) box27136_13_gram15 box27136_13_gram18
private theorem box27136_13_gram14_checked : box27136_13_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram14_run box27136_13_gram14_left_eq box27136_13_gram14_right_eq box27136_13_gram15_checked box27136_13_gram18_checked

def box27136_13_gram12 : Tree 12 := .split 0 0x0 4 7 (-92781058380763) box27136_13_gram13 box27136_13_gram14
private theorem box27136_13_gram12_checked : box27136_13_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram12_run box27136_13_gram12_left_eq box27136_13_gram12_right_eq box27136_13_gram13_checked box27136_13_gram14_checked

def box27136_13_gram8 : Tree 12 := .split 4 0x7094904371949374 3 7 (98162346027132) box27136_13_gram9 box27136_13_gram12
private theorem box27136_13_gram8_checked : box27136_13_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram8_run box27136_13_gram8_left_eq box27136_13_gram8_right_eq box27136_13_gram9_checked box27136_13_gram12_checked

private theorem box27136_13_gram25_run : box27136_13_gram7_right.bind (run row27136Orientation.signs 0 0x0) = box27136_13_gram7_right :=
  run_from_zero row27136Orientation.signs 0 box27136_13_gram7_right

private def box27136_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram7_right 0 0 3 7 (98162346027132) false).map Grid.toRows)
private def box27136_13_gram25_left : Option (Grid 12) := box27136_13_gram25_leftRows.map Grid.ofRows
private theorem box27136_13_gram25_left_eq : splitChild? row27136Orientation.signs box27136_13_gram7_right 0 0 3 7 (98162346027132) false = box27136_13_gram25_left := by decide +kernel

private def box27136_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram7_right 0 0 3 7 (98162346027132) true).map Grid.toRows)
private def box27136_13_gram25_right : Option (Grid 12) := box27136_13_gram25_rightRows.map Grid.ofRows
private theorem box27136_13_gram25_right_eq : splitChild? row27136Orientation.signs box27136_13_gram7_right 0 0 3 7 (98162346027132) true = box27136_13_gram25_right := by decide +kernel

private def box27136_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram25_left.bind (run row27136Orientation.signs 32 0x5031502153a752a750a775a3a0727032754175307430a230321071a4a17450a3a073a0727032327074307130213070323210a2744231213032102130321032707043704171437183))).map Grid.toRows)
private def box27136_13_gram26_run0 : Option (Grid 12) := box27136_13_gram26_run0Rows.map Grid.ofRows
private theorem box27136_13_gram26_run0_eq : (box27136_13_gram25_left.bind (run row27136Orientation.signs 32 0x5031502153a752a750a775a3a0727032754175307430a230321071a4a17450a3a073a0727032327074307130213070323210a2744231213032102130321032707043704171437183)) = box27136_13_gram26_run0 := by decide +kernel

private def box27136_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram26_run0.bind (run row27136Orientation.signs 4 0x5031502153a752a7))).map Grid.toRows)
private def box27136_13_gram26_run32 : Option (Grid 12) := box27136_13_gram26_run32Rows.map Grid.ofRows
private theorem box27136_13_gram26_run32_eq : (box27136_13_gram26_run0.bind (run row27136Orientation.signs 4 0x5031502153a752a7)) = box27136_13_gram26_run32 := by decide +kernel

private theorem box27136_13_gram26_run : box27136_13_gram25_left.bind (run row27136Orientation.signs 36 0x5031502153a752a750a775a3a0727032754175307430a230321071a4a17450a3a073a0727032327074307130213070323210a2744231213032102130321032707043704171437183) = box27136_13_gram26_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0x5031502153a752a750a775a3a0727032754175307430a230321071a4a17450a3a073a0727032327074307130213070323210a2744231213032102130321032707043704171437183 box27136_13_gram26_run0_eq (box27136_13_gram26_run32_eq)

def box27136_13_gram26 : Tree 12 := .close 36 0x5031502153a752a750a775a3a0727032754175307430a230321071a4a17450a3a073a0727032327074307130213070323210a2744231213032102130321032707043704171437183
private theorem box27136_13_gram26_checked : box27136_13_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram26_run (by decide +kernel)

private def box27136_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram25_right.bind (run row27136Orientation.signs 2 0x80438473))).map Grid.toRows)
private def box27136_13_gram27_run0 : Option (Grid 12) := box27136_13_gram27_run0Rows.map Grid.ofRows
private theorem box27136_13_gram27_run0_eq : (box27136_13_gram25_right.bind (run row27136Orientation.signs 2 0x80438473)) = box27136_13_gram27_run0 := by decide +kernel

private theorem box27136_13_gram27_run : box27136_13_gram25_right.bind (run row27136Orientation.signs 2 0x80438473) = box27136_13_gram27_run0 :=
  box27136_13_gram27_run0_eq

private def box27136_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram27_run0 0 0 4 7 (-49381880861807) false).map Grid.toRows)
private def box27136_13_gram27_left : Option (Grid 12) := box27136_13_gram27_leftRows.map Grid.ofRows
private theorem box27136_13_gram27_left_eq : splitChild? row27136Orientation.signs box27136_13_gram27_run0 0 0 4 7 (-49381880861807) false = box27136_13_gram27_left := by decide +kernel

private def box27136_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram27_run0 0 0 4 7 (-49381880861807) true).map Grid.toRows)
private def box27136_13_gram27_right : Option (Grid 12) := box27136_13_gram27_rightRows.map Grid.ofRows
private theorem box27136_13_gram27_right_eq : splitChild? row27136Orientation.signs box27136_13_gram27_run0 0 0 4 7 (-49381880861807) true = box27136_13_gram27_right := by decide +kernel

private def box27136_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram27_left.bind (run row27136Orientation.signs 5 0x93a471a4a1947194a974))).map Grid.toRows)
private def box27136_13_gram28_run0 : Option (Grid 12) := box27136_13_gram28_run0Rows.map Grid.ofRows
private theorem box27136_13_gram28_run0_eq : (box27136_13_gram27_left.bind (run row27136Orientation.signs 5 0x93a471a4a1947194a974)) = box27136_13_gram28_run0 := by decide +kernel

private theorem box27136_13_gram28_run : box27136_13_gram27_left.bind (run row27136Orientation.signs 5 0x93a471a4a1947194a974) = box27136_13_gram28_run0 :=
  box27136_13_gram28_run0_eq

private def box27136_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram28_run0 0 0 3 7 (109242110007976) false).map Grid.toRows)
private def box27136_13_gram28_left : Option (Grid 12) := box27136_13_gram28_leftRows.map Grid.ofRows
private theorem box27136_13_gram28_left_eq : splitChild? row27136Orientation.signs box27136_13_gram28_run0 0 0 3 7 (109242110007976) false = box27136_13_gram28_left := by decide +kernel

private def box27136_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram28_run0 0 0 3 7 (109242110007976) true).map Grid.toRows)
private def box27136_13_gram28_right : Option (Grid 12) := box27136_13_gram28_rightRows.map Grid.ofRows
private theorem box27136_13_gram28_right_eq : splitChild? row27136Orientation.signs box27136_13_gram28_run0 0 0 3 7 (109242110007976) true = box27136_13_gram28_right := by decide +kernel

private def box27136_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram28_left.bind (run row27136Orientation.signs 8 0xa073a341a0417041a174a19771437043))).map Grid.toRows)
private def box27136_13_gram29_run0 : Option (Grid 12) := box27136_13_gram29_run0Rows.map Grid.ofRows
private theorem box27136_13_gram29_run0_eq : (box27136_13_gram28_left.bind (run row27136Orientation.signs 8 0xa073a341a0417041a174a19771437043)) = box27136_13_gram29_run0 := by decide +kernel

private theorem box27136_13_gram29_run : box27136_13_gram28_left.bind (run row27136Orientation.signs 8 0xa073a341a0417041a174a19771437043) = box27136_13_gram29_run0 :=
  box27136_13_gram29_run0_eq

def box27136_13_gram29 : Tree 12 := .close 8 0xa073a341a0417041a174a19771437043
private theorem box27136_13_gram29_checked : box27136_13_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram29_run (by decide +kernel)

private def box27136_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram28_right.bind (run row27136Orientation.signs 32 0xa2b3ba53b043b498b398b198b296b9a3ba5392818271ba5121803210b198b1a5b97382712180a197a974937497818271218082738143804384738410321080737043b0517041b198b9737143))).map Grid.toRows)
private def box27136_13_gram30_run0 : Option (Grid 12) := box27136_13_gram30_run0Rows.map Grid.ofRows
private theorem box27136_13_gram30_run0_eq : (box27136_13_gram28_right.bind (run row27136Orientation.signs 32 0xa2b3ba53b043b498b398b198b296b9a3ba5392818271ba5121803210b198b1a5b97382712180a197a974937497818271218082738143804384738410321080737043b0517041b198b9737143)) = box27136_13_gram30_run0 := by decide +kernel

private def box27136_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram30_run0.bind (run row27136Orientation.signs 6 0xa2b3ba53b043b498b398b198))).map Grid.toRows)
private def box27136_13_gram30_run32 : Option (Grid 12) := box27136_13_gram30_run32Rows.map Grid.ofRows
private theorem box27136_13_gram30_run32_eq : (box27136_13_gram30_run0.bind (run row27136Orientation.signs 6 0xa2b3ba53b043b498b398b198)) = box27136_13_gram30_run32 := by decide +kernel

private theorem box27136_13_gram30_run : box27136_13_gram28_right.bind (run row27136Orientation.signs 38 0xa2b3ba53b043b498b398b198b296b9a3ba5392818271ba5121803210b198b1a5b97382712180a197a974937497818271218082738143804384738410321080737043b0517041b198b9737143) = box27136_13_gram30_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0xa2b3ba53b043b498b398b198b296b9a3ba5392818271ba5121803210b198b1a5b97382712180a197a974937497818271218082738143804384738410321080737043b0517041b198b9737143 box27136_13_gram30_run0_eq (box27136_13_gram30_run32_eq)

private def box27136_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram30_run32 0 0 4 7 (-60231675241546) false).map Grid.toRows)
private def box27136_13_gram30_left : Option (Grid 12) := box27136_13_gram30_leftRows.map Grid.ofRows
private theorem box27136_13_gram30_left_eq : splitChild? row27136Orientation.signs box27136_13_gram30_run32 0 0 4 7 (-60231675241546) false = box27136_13_gram30_left := by decide +kernel

private def box27136_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram30_run32 0 0 4 7 (-60231675241546) true).map Grid.toRows)
private def box27136_13_gram30_right : Option (Grid 12) := box27136_13_gram30_rightRows.map Grid.ofRows
private theorem box27136_13_gram30_right_eq : splitChild? row27136Orientation.signs box27136_13_gram30_run32 0 0 4 7 (-60231675241546) true = box27136_13_gram30_right := by decide +kernel

private def box27136_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram30_left.bind (run row27136Orientation.signs 19 0xb7a4ba74b7a3b781ba51b7a0b4a0ba40b498b1a5b0a470a4a174a074b0a384737143a0727041))).map Grid.toRows)
private def box27136_13_gram31_run0 : Option (Grid 12) := box27136_13_gram31_run0Rows.map Grid.ofRows
private theorem box27136_13_gram31_run0_eq : (box27136_13_gram30_left.bind (run row27136Orientation.signs 19 0xb7a4ba74b7a3b781ba51b7a0b4a0ba40b498b1a5b0a470a4a174a074b0a384737143a0727041)) = box27136_13_gram31_run0 := by decide +kernel

private theorem box27136_13_gram31_run : box27136_13_gram30_left.bind (run row27136Orientation.signs 19 0xb7a4ba74b7a3b781ba51b7a0b4a0ba40b498b1a5b0a470a4a174a074b0a384737143a0727041) = box27136_13_gram31_run0 :=
  box27136_13_gram31_run0_eq

def box27136_13_gram31 : Tree 12 := .close 19 0xb7a4ba74b7a3b781ba51b7a0b4a0ba40b498b1a5b0a470a4a174a074b0a384737143a0727041
private theorem box27136_13_gram31_checked : box27136_13_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram31_run (by decide +kernel)

private def box27136_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram30_right.bind (run row27136Orientation.signs 13 0x10b8b0a4a0748073ba53a0727041b498b39871a4937484737043))).map Grid.toRows)
private def box27136_13_gram32_run0 : Option (Grid 12) := box27136_13_gram32_run0Rows.map Grid.ofRows
private theorem box27136_13_gram32_run0_eq : (box27136_13_gram30_right.bind (run row27136Orientation.signs 13 0x10b8b0a4a0748073ba53a0727041b498b39871a4937484737043)) = box27136_13_gram32_run0 := by decide +kernel

private theorem box27136_13_gram32_run : box27136_13_gram30_right.bind (run row27136Orientation.signs 13 0x10b8b0a4a0748073ba53a0727041b498b39871a4937484737043) = box27136_13_gram32_run0 :=
  box27136_13_gram32_run0_eq

def box27136_13_gram32 : Tree 12 := .close 13 0x10b8b0a4a0748073ba53a0727041b498b39871a4937484737043
private theorem box27136_13_gram32_checked : box27136_13_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram32_run (by decide +kernel)

def box27136_13_gram30 : Tree 12 := .split 38 0xa2b3ba53b043b498b398b198b296b9a3ba5392818271ba5121803210b198b1a5b97382712180a197a974937497818271218082738143804384738410321080737043b0517041b198b9737143 4 7 (-60231675241546) box27136_13_gram31 box27136_13_gram32
private theorem box27136_13_gram30_checked : box27136_13_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram30_run box27136_13_gram30_left_eq box27136_13_gram30_right_eq box27136_13_gram31_checked box27136_13_gram32_checked

def box27136_13_gram28 : Tree 12 := .split 5 0x93a471a4a1947194a974 3 7 (109242110007976) box27136_13_gram29 box27136_13_gram30
private theorem box27136_13_gram28_checked : box27136_13_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram28_run box27136_13_gram28_left_eq box27136_13_gram28_right_eq box27136_13_gram29_checked box27136_13_gram30_checked

private def box27136_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram27_right.bind (run row27136Orientation.signs 32 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b482703292814231932171402130321032702130321091748273703232707140213032107032213032108143b043ba5121303210b498b1989174b973847381438470327071a4a9749374a174b0832173807371437043))).map Grid.toRows)
private def box27136_13_gram33_run0 : Option (Grid 12) := box27136_13_gram33_run0Rows.map Grid.ofRows
private theorem box27136_13_gram33_run0_eq : (box27136_13_gram27_right.bind (run row27136Orientation.signs 32 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b482703292814231932171402130321032702130321091748273703232707140213032107032213032108143b043ba5121303210b498b1989174b973847381438470327071a4a9749374a174b0832173807371437043)) = box27136_13_gram33_run0 := by decide +kernel

private def box27136_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram33_run0.bind (run row27136Orientation.signs 32 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b4827032928142319321714021303210327021303210))).map Grid.toRows)
private def box27136_13_gram33_run32 : Option (Grid 12) := box27136_13_gram33_run32Rows.map Grid.ofRows
private theorem box27136_13_gram33_run32_eq : (box27136_13_gram33_run0.bind (run row27136Orientation.signs 32 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b4827032928142319321714021303210327021303210)) = box27136_13_gram33_run32 := by decide +kernel

private def box27136_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram33_run32.bind (run row27136Orientation.signs 14 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210))).map Grid.toRows)
private def box27136_13_gram33_run64 : Option (Grid 12) := box27136_13_gram33_run64Rows.map Grid.ofRows
private theorem box27136_13_gram33_run64_eq : (box27136_13_gram33_run32.bind (run row27136Orientation.signs 14 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210)) = box27136_13_gram33_run64 := by decide +kernel

private theorem box27136_13_gram33_run : box27136_13_gram27_right.bind (run row27136Orientation.signs 78 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b482703292814231932171402130321032702130321091748273703232707140213032107032213032108143b043ba5121303210b498b1989174b973847381438470327071a4a9749374a174b0832173807371437043) = box27136_13_gram33_run64 :=
  run_from_eq row27136Orientation.signs 32 46 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b482703292814231932171402130321032702130321091748273703232707140213032107032213032108143b043ba5121303210b498b1989174b973847381438470327071a4a9749374a174b0832173807371437043 box27136_13_gram33_run0_eq (run_from_eq row27136Orientation.signs 32 14 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b4827032928142319321714021303210327021303210 box27136_13_gram33_run32_eq (box27136_13_gram33_run64_eq))

private def box27136_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram33_run64 0 0 3 7 (109242110007976) false).map Grid.toRows)
private def box27136_13_gram33_left : Option (Grid 12) := box27136_13_gram33_leftRows.map Grid.ofRows
private theorem box27136_13_gram33_left_eq : splitChild? row27136Orientation.signs box27136_13_gram33_run64 0 0 3 7 (109242110007976) false = box27136_13_gram33_left := by decide +kernel

private def box27136_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_13_gram33_run64 0 0 3 7 (109242110007976) true).map Grid.toRows)
private def box27136_13_gram33_right : Option (Grid 12) := box27136_13_gram33_rightRows.map Grid.ofRows
private theorem box27136_13_gram33_right_eq : splitChild? row27136Orientation.signs box27136_13_gram33_run64 0 0 3 7 (109242110007976) true = box27136_13_gram33_right := by decide +kernel

private def box27136_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram33_left.bind (run row27136Orientation.signs 5 0x70437032327073207043))).map Grid.toRows)
private def box27136_13_gram34_run0 : Option (Grid 12) := box27136_13_gram34_run0Rows.map Grid.ofRows
private theorem box27136_13_gram34_run0_eq : (box27136_13_gram33_left.bind (run row27136Orientation.signs 5 0x70437032327073207043)) = box27136_13_gram34_run0 := by decide +kernel

private theorem box27136_13_gram34_run : box27136_13_gram33_left.bind (run row27136Orientation.signs 5 0x70437032327073207043) = box27136_13_gram34_run0 :=
  box27136_13_gram34_run0_eq

def box27136_13_gram34 : Tree 12 := .close 5 0x70437032327073207043
private theorem box27136_13_gram34_checked : box27136_13_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box27136_13_gram34_run (by decide +kernel)

private def box27136_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram33_right.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b0438043769264927032b7819281827142717541423193213270714021303210b7a8b498b398b198a87491749074b9a384738273ba537143713270329321b4a06470327021303210))).map Grid.toRows)
private def box27136_13_gram35_run0 : Option (Grid 12) := box27136_13_gram35_run0Rows.map Grid.ofRows
private theorem box27136_13_gram35_run0_eq : (box27136_13_gram33_right.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b0438043769264927032b7819281827142717541423193213270714021303210b7a8b498b398b198a87491749074b9a384738273ba537143713270329321b4a06470327021303210)) = box27136_13_gram35_run0 := by decide +kernel

private def box27136_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram35_run0.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b043804376926492))).map Grid.toRows)
private def box27136_13_gram35_run32 : Option (Grid 12) := box27136_13_gram35_run32Rows.map Grid.ofRows
private theorem box27136_13_gram35_run32_eq : (box27136_13_gram35_run0.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b043804376926492)) = box27136_13_gram35_run32 := by decide +kernel

private def box27136_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram35_run32.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273))).map Grid.toRows)
private def box27136_13_gram35_run64 : Option (Grid 12) := box27136_13_gram35_run64Rows.map Grid.ofRows
private theorem box27136_13_gram35_run64_eq : (box27136_13_gram35_run32.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273)) = box27136_13_gram35_run64 := by decide +kernel

private def box27136_13_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram35_run64.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072))).map Grid.toRows)
private def box27136_13_gram35_run96 : Option (Grid 12) := box27136_13_gram35_run96Rows.map Grid.ofRows
private theorem box27136_13_gram35_run96_eq : (box27136_13_gram35_run64.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072)) = box27136_13_gram35_run96 := by decide +kernel

private def box27136_13_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram35_run96.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b7438143906276429781928182714271754142315421))).map Grid.toRows)
private def box27136_13_gram35_run128 : Option (Grid 12) := box27136_13_gram35_run128Rows.map Grid.ofRows
private theorem box27136_13_gram35_run128_eq : (box27136_13_gram35_run96.bind (run row27136Orientation.signs 32 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b7438143906276429781928182714271754142315421)) = box27136_13_gram35_run128 := by decide +kernel

private def box27136_13_gram35_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram35_run128.bind (run row27136Orientation.signs 16 0x716575a46574617465b354b37483b45361927642928154714271754142315421))).map Grid.toRows)
private def box27136_13_gram35_run160 : Option (Grid 12) := box27136_13_gram35_run160Rows.map Grid.ofRows
private theorem box27136_13_gram35_run160_eq : (box27136_13_gram35_run128.bind (run row27136Orientation.signs 16 0x716575a46574617465b354b37483b45361927642928154714271754142315421)) = box27136_13_gram35_run160 := by decide +kernel

private theorem box27136_13_gram35_run : box27136_13_gram33_right.bind (run row27136Orientation.signs 176 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b0438043769264927032b7819281827142717541423193213270714021303210b7a8b498b398b198a87491749074b9a384738273ba537143713270329321b4a06470327021303210) = box27136_13_gram35_run160 :=
  run_from_eq row27136Orientation.signs 32 144 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b0438043769264927032b7819281827142717541423193213270714021303210b7a8b498b398b198a87491749074b9a384738273ba537143713270329321b4a06470327021303210 box27136_13_gram35_run0_eq (run_from_eq row27136Orientation.signs 32 112 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b043804376926492 box27136_13_gram35_run32_eq (run_from_eq row27136Orientation.signs 32 80 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273 box27136_13_gram35_run64_eq (run_from_eq row27136Orientation.signs 32 48 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072 box27136_13_gram35_run96_eq (run_from_eq row27136Orientation.signs 32 16 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b7438143906276429781928182714271754142315421 box27136_13_gram35_run128_eq (box27136_13_gram35_run160_eq)))))

def box27136_13_gram35 : Tree 12 := .close 176 0x716575a46574617465b354b37483b453619276429281547142717541423154215321849021806320321042bab498b39852a76497b296b986927671b586948094938474838273b763ba53b74381439062764297819281827142717541423154215321b4a084902180647032709740934071407130862063203210b498b398b19852a7649792766394917454b352b3b9a3b4738273b763ba53814380436092a072906276427032928182714271754142315421849064703270934071407130213063203210b39854a752a764976397b296927663949174607454b352b3b9a38273ba53649290627642703292814271754142319321647032707140213061203210b39852a7b29692769174607454b3b9a3b4738273ba538143b0438043769264927032b7819281827142717541423193213270714021303210b7a8b498b398b198a87491749074b9a384738273ba537143713270329321b4a06470327021303210
private theorem box27136_13_gram35_checked : box27136_13_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram35_run (by decide +kernel)

def box27136_13_gram33 : Tree 12 := .split 78 0xb398ba53a0727032932121303210b398b9a3ba539321327021303210b3989276a2749174b9a3ba5376927032928193213270714021303210b39892769174b9a38273ba537692b482703292814231932171402130321032702130321091748273703232707140213032107032213032108143b043ba5121303210b498b1989174b973847381438470327071a4a9749374a174b0832173807371437043 3 7 (109242110007976) box27136_13_gram34 box27136_13_gram35
private theorem box27136_13_gram33_checked : box27136_13_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram33_run box27136_13_gram33_left_eq box27136_13_gram33_right_eq box27136_13_gram34_checked box27136_13_gram35_checked

def box27136_13_gram27 : Tree 12 := .split 2 0x80438473 4 7 (-49381880861807) box27136_13_gram28 box27136_13_gram33
private theorem box27136_13_gram27_checked : box27136_13_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram27_run box27136_13_gram27_left_eq box27136_13_gram27_right_eq box27136_13_gram28_checked box27136_13_gram33_checked

def box27136_13_gram25 : Tree 12 := .split 0 0x0 3 7 (98162346027132) box27136_13_gram26 box27136_13_gram27
private theorem box27136_13_gram25_checked : box27136_13_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram25_run box27136_13_gram25_left_eq box27136_13_gram25_right_eq box27136_13_gram26_checked box27136_13_gram27_checked

def box27136_13_gram7 : Tree 12 := .split 0 0x0 4 7 (-71081469621285) box27136_13_gram8 box27136_13_gram25
private theorem box27136_13_gram7_checked : box27136_13_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram7_run box27136_13_gram7_left_eq box27136_13_gram7_right_eq box27136_13_gram8_checked box27136_13_gram25_checked

def box27136_13_gram3 : Tree 12 := .split 0 0x0 3 7 (76002818065444) box27136_13_gram4 box27136_13_gram7
private theorem box27136_13_gram3_checked : box27136_13_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27136_13_gram3_run box27136_13_gram3_left_eq box27136_13_gram3_right_eq box27136_13_gram4_checked box27136_13_gram7_checked

def box27136_13_gram1 : Tree 12 := .split 0 0x0 4 7 (-114480647140241) box27136_13_gram2 box27136_13_gram3
theorem box27136_13_gram1_checked : box27136_13_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27136_13_gram1_run box27136_13_gram1_left_eq box27136_13_gram1_right_eq box27136_13_gram2_checked box27136_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
