module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173))).map Grid.toRows)
private def box12134_12_gram2_run0 : Option (Grid 12) := box12134_12_gram2_run0Rows.map Grid.ofRows
private theorem box12134_12_gram2_run0_eq : (box12134_12_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173)) = box12134_12_gram2_run0 := by decide +kernel

private theorem box12134_12_gram2_run : box12134_12_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173) = box12134_12_gram2_run0 :=
  box12134_12_gram2_run0_eq

private def box12134_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram2_run0 0 0 9 10 (117589355706549) false).map Grid.toRows)
private def box12134_12_gram2_left : Option (Grid 12) := box12134_12_gram2_leftRows.map Grid.ofRows
private theorem box12134_12_gram2_left_eq : splitChild? row12134Orientation.signs box12134_12_gram2_run0 0 0 9 10 (117589355706549) false = box12134_12_gram2_left := by decide +kernel

private def box12134_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram2_run0 0 0 9 10 (117589355706549) true).map Grid.toRows)
private def box12134_12_gram2_right : Option (Grid 12) := box12134_12_gram2_rightRows.map Grid.ofRows
private theorem box12134_12_gram2_right_eq : splitChild? row12134Orientation.signs box12134_12_gram2_run0 0 0 9 10 (117589355706549) true = box12134_12_gram2_right := by decide +kernel

private def box12134_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram2_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_12_gram3_run0 : Option (Grid 12) := box12134_12_gram3_run0Rows.map Grid.ofRows
private theorem box12134_12_gram3_run0_eq : (box12134_12_gram2_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_12_gram3_run0 := by decide +kernel

private theorem box12134_12_gram3_run : box12134_12_gram2_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_12_gram3_run0 :=
  box12134_12_gram3_run0_eq

private def box12134_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram3_run0 0 0 3 9 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram3_left : Option (Grid 12) := box12134_12_gram3_leftRows.map Grid.ofRows
private theorem box12134_12_gram3_left_eq : splitChild? row12134Orientation.signs box12134_12_gram3_run0 0 0 3 9 (72088758595503) false = box12134_12_gram3_left := by decide +kernel

private def box12134_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram3_run0 0 0 3 9 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram3_right : Option (Grid 12) := box12134_12_gram3_rightRows.map Grid.ofRows
private theorem box12134_12_gram3_right_eq : splitChild? row12134Orientation.signs box12134_12_gram3_run0 0 0 3 9 (72088758595503) true = box12134_12_gram3_right := by decide +kernel

private theorem box12134_12_gram4_run : box12134_12_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram3_left

private def box12134_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram3_left 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box12134_12_gram4_left : Option (Grid 12) := box12134_12_gram4_leftRows.map Grid.ofRows
private theorem box12134_12_gram4_left_eq : splitChild? row12134Orientation.signs box12134_12_gram3_left 0 0 3 10 (-163089952817595) false = box12134_12_gram4_left := by decide +kernel

private def box12134_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram3_left 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box12134_12_gram4_right : Option (Grid 12) := box12134_12_gram4_rightRows.map Grid.ofRows
private theorem box12134_12_gram4_right_eq : splitChild? row12134Orientation.signs box12134_12_gram3_left 0 0 3 10 (-163089952817595) true = box12134_12_gram4_right := by decide +kernel

private def box12134_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram4_left.bind (run row12134Orientation.signs 16 0xa04343b9b3a7b794a3949783b4a987a3a893a94343a1a394a873a173a94343a1))).map Grid.toRows)
private def box12134_12_gram5_run0 : Option (Grid 12) := box12134_12_gram5_run0Rows.map Grid.ofRows
private theorem box12134_12_gram5_run0_eq : (box12134_12_gram4_left.bind (run row12134Orientation.signs 16 0xa04343b9b3a7b794a3949783b4a987a3a893a94343a1a394a873a173a94343a1)) = box12134_12_gram5_run0 := by decide +kernel

private theorem box12134_12_gram5_run : box12134_12_gram4_left.bind (run row12134Orientation.signs 16 0xa04343b9b3a7b794a3949783b4a987a3a893a94343a1a394a873a173a94343a1) = box12134_12_gram5_run0 :=
  box12134_12_gram5_run0_eq

def box12134_12_gram5 : Tree 12 := .close 16 0xa04343b9b3a7b794a3949783b4a987a3a893a94343a1a394a873a173a94343a1
private theorem box12134_12_gram5_checked : box12134_12_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram5_run (by decide +kernel)

private def box12134_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_12_gram6_run0 : Option (Grid 12) := box12134_12_gram6_run0Rows.map Grid.ofRows
private theorem box12134_12_gram6_run0_eq : (box12134_12_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_12_gram6_run0 := by decide +kernel

private theorem box12134_12_gram6_run : box12134_12_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_12_gram6_run0 :=
  box12134_12_gram6_run0_eq

private def box12134_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram6_run0 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram6_left : Option (Grid 12) := box12134_12_gram6_leftRows.map Grid.ofRows
private theorem box12134_12_gram6_left_eq : splitChild? row12134Orientation.signs box12134_12_gram6_run0 0 0 9 10 (72088758595503) false = box12134_12_gram6_left := by decide +kernel

private def box12134_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram6_run0 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram6_right : Option (Grid 12) := box12134_12_gram6_rightRows.map Grid.ofRows
private theorem box12134_12_gram6_right_eq : splitChild? row12134Orientation.signs box12134_12_gram6_run0 0 0 9 10 (72088758595503) true = box12134_12_gram6_right := by decide +kernel

private def box12134_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_12_gram7_run0 : Option (Grid 12) := box12134_12_gram7_run0Rows.map Grid.ofRows
private theorem box12134_12_gram7_run0_eq : (box12134_12_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_12_gram7_run0 := by decide +kernel

private theorem box12134_12_gram7_run : box12134_12_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_12_gram7_run0 :=
  box12134_12_gram7_run0_eq

def box12134_12_gram7 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_12_gram7_checked : box12134_12_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram7_run (by decide +kernel)

private def box12134_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram6_right.bind (run row12134Orientation.signs 17 0xb3a9b3a793a7b794b394a394b49397ba43b9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_12_gram8_run0 : Option (Grid 12) := box12134_12_gram8_run0Rows.map Grid.ofRows
private theorem box12134_12_gram8_run0_eq : (box12134_12_gram6_right.bind (run row12134Orientation.signs 17 0xb3a9b3a793a7b794b394a394b49397ba43b9b3a7b794b3949783b4a943a987a3a893)) = box12134_12_gram8_run0 := by decide +kernel

private theorem box12134_12_gram8_run : box12134_12_gram6_right.bind (run row12134Orientation.signs 17 0xb3a9b3a793a7b794b394a394b49397ba43b9b3a7b794b3949783b4a943a987a3a893) = box12134_12_gram8_run0 :=
  box12134_12_gram8_run0_eq

def box12134_12_gram8 : Tree 12 := .close 17 0xb3a9b3a793a7b794b394a394b49397ba43b9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_12_gram8_checked : box12134_12_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram8_run (by decide +kernel)

def box12134_12_gram6 : Tree 12 := .split 3 0x978387a3a893 9 10 (72088758595503) box12134_12_gram7 box12134_12_gram8
private theorem box12134_12_gram6_checked : box12134_12_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram6_run box12134_12_gram6_left_eq box12134_12_gram6_right_eq box12134_12_gram7_checked box12134_12_gram8_checked

def box12134_12_gram4 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box12134_12_gram5 box12134_12_gram6
private theorem box12134_12_gram4_checked : box12134_12_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram4_run box12134_12_gram4_left_eq box12134_12_gram4_right_eq box12134_12_gram5_checked box12134_12_gram6_checked

private theorem box12134_12_gram9_run : box12134_12_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram3_right

private def box12134_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram3_right 0 0 3 10 (-163089952817595) false).map Grid.toRows)
private def box12134_12_gram9_left : Option (Grid 12) := box12134_12_gram9_leftRows.map Grid.ofRows
private theorem box12134_12_gram9_left_eq : splitChild? row12134Orientation.signs box12134_12_gram3_right 0 0 3 10 (-163089952817595) false = box12134_12_gram9_left := by decide +kernel

private def box12134_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram3_right 0 0 3 10 (-163089952817595) true).map Grid.toRows)
private def box12134_12_gram9_right : Option (Grid 12) := box12134_12_gram9_rightRows.map Grid.ofRows
private theorem box12134_12_gram9_right_eq : splitChild? row12134Orientation.signs box12134_12_gram3_right 0 0 3 10 (-163089952817595) true = box12134_12_gram9_right := by decide +kernel

private def box12134_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram9_left.bind (run row12134Orientation.signs 19 0xb1a7b1947194b1a39183a173b3a7b79471948174978381738743849343a191a487a3a873a173))).map Grid.toRows)
private def box12134_12_gram10_run0 : Option (Grid 12) := box12134_12_gram10_run0Rows.map Grid.ofRows
private theorem box12134_12_gram10_run0_eq : (box12134_12_gram9_left.bind (run row12134Orientation.signs 19 0xb1a7b1947194b1a39183a173b3a7b79471948174978381738743849343a191a487a3a873a173)) = box12134_12_gram10_run0 := by decide +kernel

private theorem box12134_12_gram10_run : box12134_12_gram9_left.bind (run row12134Orientation.signs 19 0xb1a7b1947194b1a39183a173b3a7b79471948174978381738743849343a191a487a3a873a173) = box12134_12_gram10_run0 :=
  box12134_12_gram10_run0_eq

def box12134_12_gram10 : Tree 12 := .close 19 0xb1a7b1947194b1a39183a173b3a7b79471948174978381738743849343a191a487a3a873a173
private theorem box12134_12_gram10_checked : box12134_12_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram10_run (by decide +kernel)

private theorem box12134_12_gram11_run : box12134_12_gram9_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram9_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram9_right

private def box12134_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram9_right 0 0 9 10 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram11_left : Option (Grid 12) := box12134_12_gram11_leftRows.map Grid.ofRows
private theorem box12134_12_gram11_left_eq : splitChild? row12134Orientation.signs box12134_12_gram9_right 0 0 9 10 (72088758595503) false = box12134_12_gram11_left := by decide +kernel

private def box12134_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram9_right 0 0 9 10 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram11_right : Option (Grid 12) := box12134_12_gram11_rightRows.map Grid.ofRows
private theorem box12134_12_gram11_right_eq : splitChild? row12134Orientation.signs box12134_12_gram9_right 0 0 9 10 (72088758595503) true = box12134_12_gram11_right := by decide +kernel

private def box12134_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram11_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_12_gram12_run0 : Option (Grid 12) := box12134_12_gram12_run0Rows.map Grid.ofRows
private theorem box12134_12_gram12_run0_eq : (box12134_12_gram11_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_12_gram12_run0 := by decide +kernel

private theorem box12134_12_gram12_run : box12134_12_gram11_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_12_gram12_run0 :=
  box12134_12_gram12_run0_eq

def box12134_12_gram12 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_12_gram12_checked : box12134_12_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram12_run (by decide +kernel)

private def box12134_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_12_gram13_run0 : Option (Grid 12) := box12134_12_gram13_run0Rows.map Grid.ofRows
private theorem box12134_12_gram13_run0_eq : (box12134_12_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_12_gram13_run0 := by decide +kernel

private theorem box12134_12_gram13_run : box12134_12_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_12_gram13_run0 :=
  box12134_12_gram13_run0_eq

private def box12134_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram13_run0 0 0 3 9 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram13_left : Option (Grid 12) := box12134_12_gram13_leftRows.map Grid.ofRows
private theorem box12134_12_gram13_left_eq : splitChild? row12134Orientation.signs box12134_12_gram13_run0 0 0 3 9 (94839057151026) false = box12134_12_gram13_left := by decide +kernel

private def box12134_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram13_run0 0 0 3 9 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram13_right : Option (Grid 12) := box12134_12_gram13_rightRows.map Grid.ofRows
private theorem box12134_12_gram13_right_eq : splitChild? row12134Orientation.signs box12134_12_gram13_run0 0 0 3 9 (94839057151026) true = box12134_12_gram13_right := by decide +kernel

private def box12134_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram13_left.bind (run row12134Orientation.signs 18 0xa43043b9b3a7b794a394b493a073a043403143b9b3a7b794b3949783708343a987a3a893))).map Grid.toRows)
private def box12134_12_gram14_run0 : Option (Grid 12) := box12134_12_gram14_run0Rows.map Grid.ofRows
private theorem box12134_12_gram14_run0_eq : (box12134_12_gram13_left.bind (run row12134Orientation.signs 18 0xa43043b9b3a7b794a394b493a073a043403143b9b3a7b794b3949783708343a987a3a893)) = box12134_12_gram14_run0 := by decide +kernel

private theorem box12134_12_gram14_run : box12134_12_gram13_left.bind (run row12134Orientation.signs 18 0xa43043b9b3a7b794a394b493a073a043403143b9b3a7b794b3949783708343a987a3a893) = box12134_12_gram14_run0 :=
  box12134_12_gram14_run0_eq

def box12134_12_gram14 : Tree 12 := .close 18 0xa43043b9b3a7b794a394b493a073a043403143b9b3a7b794b3949783708343a987a3a893
private theorem box12134_12_gram14_checked : box12134_12_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram14_run (by decide +kernel)

private theorem box12134_12_gram15_run : box12134_12_gram13_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram13_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram13_right

private def box12134_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram13_right 0 0 3 10 (-140339654262072) false).map Grid.toRows)
private def box12134_12_gram15_left : Option (Grid 12) := box12134_12_gram15_leftRows.map Grid.ofRows
private theorem box12134_12_gram15_left_eq : splitChild? row12134Orientation.signs box12134_12_gram13_right 0 0 3 10 (-140339654262072) false = box12134_12_gram15_left := by decide +kernel

private def box12134_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram13_right 0 0 3 10 (-140339654262072) true).map Grid.toRows)
private def box12134_12_gram15_right : Option (Grid 12) := box12134_12_gram15_rightRows.map Grid.ofRows
private theorem box12134_12_gram15_right_eq : splitChild? row12134Orientation.signs box12134_12_gram13_right 0 0 3 10 (-140339654262072) true = box12134_12_gram15_right := by decide +kernel

private def box12134_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram15_left.bind (run row12134Orientation.signs 15 0xb1a7b194a19471949174918397bab794817484939783817343a787a3a893))).map Grid.toRows)
private def box12134_12_gram16_run0 : Option (Grid 12) := box12134_12_gram16_run0Rows.map Grid.ofRows
private theorem box12134_12_gram16_run0_eq : (box12134_12_gram15_left.bind (run row12134Orientation.signs 15 0xb1a7b194a19471949174918397bab794817484939783817343a787a3a893)) = box12134_12_gram16_run0 := by decide +kernel

private theorem box12134_12_gram16_run : box12134_12_gram15_left.bind (run row12134Orientation.signs 15 0xb1a7b194a19471949174918397bab794817484939783817343a787a3a893) = box12134_12_gram16_run0 :=
  box12134_12_gram16_run0_eq

def box12134_12_gram16 : Tree 12 := .close 15 0xb1a7b194a19471949174918397bab794817484939783817343a787a3a893
private theorem box12134_12_gram16_checked : box12134_12_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram16_run (by decide +kernel)

private def box12134_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram15_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893))).map Grid.toRows)
private def box12134_12_gram17_run0 : Option (Grid 12) := box12134_12_gram17_run0Rows.map Grid.ofRows
private theorem box12134_12_gram17_run0_eq : (box12134_12_gram15_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893)) = box12134_12_gram17_run0 := by decide +kernel

private theorem box12134_12_gram17_run : box12134_12_gram15_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b79497a3978387a3a893) = box12134_12_gram17_run0 :=
  box12134_12_gram17_run0_eq

def box12134_12_gram17 : Tree 12 := .close 8 0x304143b9b3a7b79497a3978387a3a893
private theorem box12134_12_gram17_checked : box12134_12_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram17_run (by decide +kernel)

def box12134_12_gram15 : Tree 12 := .split 0 0x0 3 10 (-140339654262072) box12134_12_gram16 box12134_12_gram17
private theorem box12134_12_gram15_checked : box12134_12_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram15_run box12134_12_gram15_left_eq box12134_12_gram15_right_eq box12134_12_gram16_checked box12134_12_gram17_checked

def box12134_12_gram13 : Tree 12 := .split 1 0xb4a9 3 9 (94839057151026) box12134_12_gram14 box12134_12_gram15
private theorem box12134_12_gram13_checked : box12134_12_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram13_run box12134_12_gram13_left_eq box12134_12_gram13_right_eq box12134_12_gram14_checked box12134_12_gram15_checked

def box12134_12_gram11 : Tree 12 := .split 0 0x0 9 10 (72088758595503) box12134_12_gram12 box12134_12_gram13
private theorem box12134_12_gram11_checked : box12134_12_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram11_run box12134_12_gram11_left_eq box12134_12_gram11_right_eq box12134_12_gram12_checked box12134_12_gram13_checked

def box12134_12_gram9 : Tree 12 := .split 0 0x0 3 10 (-163089952817595) box12134_12_gram10 box12134_12_gram11
private theorem box12134_12_gram9_checked : box12134_12_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram9_run box12134_12_gram9_left_eq box12134_12_gram9_right_eq box12134_12_gram10_checked box12134_12_gram11_checked

def box12134_12_gram3 : Tree 12 := .split 2 0xb4a997a4 3 9 (72088758595503) box12134_12_gram4 box12134_12_gram9
private theorem box12134_12_gram3_checked : box12134_12_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram3_run box12134_12_gram3_left_eq box12134_12_gram3_right_eq box12134_12_gram4_checked box12134_12_gram9_checked

private def box12134_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_12_gram18_run0 : Option (Grid 12) := box12134_12_gram18_run0Rows.map Grid.ofRows
private theorem box12134_12_gram18_run0_eq : (box12134_12_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_12_gram18_run0 := by decide +kernel

private theorem box12134_12_gram18_run : box12134_12_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_12_gram18_run0 :=
  box12134_12_gram18_run0_eq

private def box12134_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram18_run0 0 0 3 9 (72088758595503) false).map Grid.toRows)
private def box12134_12_gram18_left : Option (Grid 12) := box12134_12_gram18_leftRows.map Grid.ofRows
private theorem box12134_12_gram18_left_eq : splitChild? row12134Orientation.signs box12134_12_gram18_run0 0 0 3 9 (72088758595503) false = box12134_12_gram18_left := by decide +kernel

private def box12134_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram18_run0 0 0 3 9 (72088758595503) true).map Grid.toRows)
private def box12134_12_gram18_right : Option (Grid 12) := box12134_12_gram18_rightRows.map Grid.ofRows
private theorem box12134_12_gram18_right_eq : splitChild? row12134Orientation.signs box12134_12_gram18_run0 0 0 3 9 (72088758595503) true = box12134_12_gram18_right := by decide +kernel

private theorem box12134_12_gram19_run : box12134_12_gram18_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram18_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram18_left

private def box12134_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram18_left 0 0 9 10 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram19_left : Option (Grid 12) := box12134_12_gram19_leftRows.map Grid.ofRows
private theorem box12134_12_gram19_left_eq : splitChild? row12134Orientation.signs box12134_12_gram18_left 0 0 9 10 (163089952817594) false = box12134_12_gram19_left := by decide +kernel

private def box12134_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram18_left 0 0 9 10 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram19_right : Option (Grid 12) := box12134_12_gram19_rightRows.map Grid.ofRows
private theorem box12134_12_gram19_right_eq : splitChild? row12134Orientation.signs box12134_12_gram18_left 0 0 9 10 (163089952817594) true = box12134_12_gram19_right := by decide +kernel

private def box12134_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram19_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394))).map Grid.toRows)
private def box12134_12_gram20_run0 : Option (Grid 12) := box12134_12_gram20_run0Rows.map Grid.ofRows
private theorem box12134_12_gram20_run0_eq : (box12134_12_gram19_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394)) = box12134_12_gram20_run0 := by decide +kernel

private theorem box12134_12_gram20_run : box12134_12_gram19_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394) = box12134_12_gram20_run0 :=
  box12134_12_gram20_run0_eq

private def box12134_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram20_run0 0 0 3 10 (-151283110259734) false).map Grid.toRows)
private def box12134_12_gram20_left : Option (Grid 12) := box12134_12_gram20_leftRows.map Grid.ofRows
private theorem box12134_12_gram20_left_eq : splitChild? row12134Orientation.signs box12134_12_gram20_run0 0 0 3 10 (-151283110259734) false = box12134_12_gram20_left := by decide +kernel

private def box12134_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram20_run0 0 0 3 10 (-151283110259734) true).map Grid.toRows)
private def box12134_12_gram20_right : Option (Grid 12) := box12134_12_gram20_rightRows.map Grid.ofRows
private theorem box12134_12_gram20_right_eq : splitChild? row12134Orientation.signs box12134_12_gram20_run0 0 0 3 10 (-151283110259734) true = box12134_12_gram20_right := by decide +kernel

private def box12134_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram20_left.bind (run row12134Orientation.signs 18 0x974397a1431091744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173))).map Grid.toRows)
private def box12134_12_gram21_run0 : Option (Grid 12) := box12134_12_gram21_run0Rows.map Grid.ofRows
private theorem box12134_12_gram21_run0_eq : (box12134_12_gram20_left.bind (run row12134Orientation.signs 18 0x974397a1431091744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173)) = box12134_12_gram21_run0 := by decide +kernel

private theorem box12134_12_gram21_run : box12134_12_gram20_left.bind (run row12134Orientation.signs 18 0x974397a1431091744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173) = box12134_12_gram21_run0 :=
  box12134_12_gram21_run0_eq

def box12134_12_gram21 : Tree 12 := .close 18 0x974397a1431091744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173
private theorem box12134_12_gram21_checked : box12134_12_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram21_run (by decide +kernel)

private def box12134_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram20_right.bind (run row12134Orientation.signs 10 0xa04343b9b3a7b794b39497bab794978387a3a893))).map Grid.toRows)
private def box12134_12_gram22_run0 : Option (Grid 12) := box12134_12_gram22_run0Rows.map Grid.ofRows
private theorem box12134_12_gram22_run0_eq : (box12134_12_gram20_right.bind (run row12134Orientation.signs 10 0xa04343b9b3a7b794b39497bab794978387a3a893)) = box12134_12_gram22_run0 := by decide +kernel

private theorem box12134_12_gram22_run : box12134_12_gram20_right.bind (run row12134Orientation.signs 10 0xa04343b9b3a7b794b39497bab794978387a3a893) = box12134_12_gram22_run0 :=
  box12134_12_gram22_run0_eq

def box12134_12_gram22 : Tree 12 := .close 10 0xa04343b9b3a7b794b39497bab794978387a3a893
private theorem box12134_12_gram22_checked : box12134_12_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram22_run (by decide +kernel)

def box12134_12_gram20 : Tree 12 := .split 3 0x97bab4a9a394 3 10 (-151283110259734) box12134_12_gram21 box12134_12_gram22
private theorem box12134_12_gram20_checked : box12134_12_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram20_run box12134_12_gram20_left_eq box12134_12_gram20_right_eq box12134_12_gram21_checked box12134_12_gram22_checked

private def box12134_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram19_right.bind (run row12134Orientation.signs 8 0xa09595809031917497ba97a595a491a4))).map Grid.toRows)
private def box12134_12_gram23_run0 : Option (Grid 12) := box12134_12_gram23_run0Rows.map Grid.ofRows
private theorem box12134_12_gram23_run0_eq : (box12134_12_gram19_right.bind (run row12134Orientation.signs 8 0xa09595809031917497ba97a595a491a4)) = box12134_12_gram23_run0 := by decide +kernel

private theorem box12134_12_gram23_run : box12134_12_gram19_right.bind (run row12134Orientation.signs 8 0xa09595809031917497ba97a595a491a4) = box12134_12_gram23_run0 :=
  box12134_12_gram23_run0_eq

def box12134_12_gram23 : Tree 12 := .close 8 0xa09595809031917497ba97a595a491a4
private theorem box12134_12_gram23_checked : box12134_12_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram23_run (by decide +kernel)

def box12134_12_gram19 : Tree 12 := .split 0 0x0 9 10 (163089952817594) box12134_12_gram20 box12134_12_gram23
private theorem box12134_12_gram19_checked : box12134_12_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram19_run box12134_12_gram19_left_eq box12134_12_gram19_right_eq box12134_12_gram20_checked box12134_12_gram23_checked

private def box12134_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram18_right.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_12_gram24_run0 : Option (Grid 12) := box12134_12_gram24_run0Rows.map Grid.ofRows
private theorem box12134_12_gram24_run0_eq : (box12134_12_gram18_right.bind (run row12134Orientation.signs 1 0xa394)) = box12134_12_gram24_run0 := by decide +kernel

private theorem box12134_12_gram24_run : box12134_12_gram18_right.bind (run row12134Orientation.signs 1 0xa394) = box12134_12_gram24_run0 :=
  box12134_12_gram24_run0_eq

private def box12134_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram24_run0 0 0 9 10 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram24_left : Option (Grid 12) := box12134_12_gram24_leftRows.map Grid.ofRows
private theorem box12134_12_gram24_left_eq : splitChild? row12134Orientation.signs box12134_12_gram24_run0 0 0 9 10 (163089952817594) false = box12134_12_gram24_left := by decide +kernel

private def box12134_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram24_run0 0 0 9 10 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram24_right : Option (Grid 12) := box12134_12_gram24_rightRows.map Grid.ofRows
private theorem box12134_12_gram24_right_eq : splitChild? row12134Orientation.signs box12134_12_gram24_run0 0 0 9 10 (163089952817594) true = box12134_12_gram24_right := by decide +kernel

private def box12134_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram24_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_12_gram25_run0 : Option (Grid 12) := box12134_12_gram25_run0Rows.map Grid.ofRows
private theorem box12134_12_gram25_run0_eq : (box12134_12_gram24_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_12_gram25_run0 := by decide +kernel

private theorem box12134_12_gram25_run : box12134_12_gram24_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_12_gram25_run0 :=
  box12134_12_gram25_run0_eq

private def box12134_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram25_run0 0 0 3 10 (-155167810870296) false).map Grid.toRows)
private def box12134_12_gram25_left : Option (Grid 12) := box12134_12_gram25_leftRows.map Grid.ofRows
private theorem box12134_12_gram25_left_eq : splitChild? row12134Orientation.signs box12134_12_gram25_run0 0 0 3 10 (-155167810870296) false = box12134_12_gram25_left := by decide +kernel

private def box12134_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram25_run0 0 0 3 10 (-155167810870296) true).map Grid.toRows)
private def box12134_12_gram25_right : Option (Grid 12) := box12134_12_gram25_rightRows.map Grid.ofRows
private theorem box12134_12_gram25_right_eq : splitChild? row12134Orientation.signs box12134_12_gram25_run0 0 0 3 10 (-155167810870296) true = box12134_12_gram25_right := by decide +kernel

private def box12134_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram25_left.bind (run row12134Orientation.signs 19 0x407140314310719497834073874370314031719484939783708343a1a19487a391a3a893a873))).map Grid.toRows)
private def box12134_12_gram26_run0 : Option (Grid 12) := box12134_12_gram26_run0Rows.map Grid.ofRows
private theorem box12134_12_gram26_run0_eq : (box12134_12_gram25_left.bind (run row12134Orientation.signs 19 0x407140314310719497834073874370314031719484939783708343a1a19487a391a3a893a873)) = box12134_12_gram26_run0 := by decide +kernel

private theorem box12134_12_gram26_run : box12134_12_gram25_left.bind (run row12134Orientation.signs 19 0x407140314310719497834073874370314031719484939783708343a1a19487a391a3a893a873) = box12134_12_gram26_run0 :=
  box12134_12_gram26_run0_eq

def box12134_12_gram26 : Tree 12 := .close 19 0x407140314310719497834073874370314031719484939783708343a1a19487a391a3a893a873
private theorem box12134_12_gram26_checked : box12134_12_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram26_run (by decide +kernel)

private theorem box12134_12_gram27_run : box12134_12_gram25_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram25_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram25_right

private def box12134_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram25_right 0 0 3 9 (94839057151026) false).map Grid.toRows)
private def box12134_12_gram27_left : Option (Grid 12) := box12134_12_gram27_leftRows.map Grid.ofRows
private theorem box12134_12_gram27_left_eq : splitChild? row12134Orientation.signs box12134_12_gram25_right 0 0 3 9 (94839057151026) false = box12134_12_gram27_left := by decide +kernel

private def box12134_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram25_right 0 0 3 9 (94839057151026) true).map Grid.toRows)
private def box12134_12_gram27_right : Option (Grid 12) := box12134_12_gram27_rightRows.map Grid.ofRows
private theorem box12134_12_gram27_right_eq : splitChild? row12134Orientation.signs box12134_12_gram25_right 0 0 3 9 (94839057151026) true = box12134_12_gram27_right := by decide +kernel

private def box12134_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram27_left.bind (run row12134Orientation.signs 21 0x43b9b4a84398b3a7b794978184718193917497ba43bab3a7b794b39497bab79497839183817387a3a893))).map Grid.toRows)
private def box12134_12_gram28_run0 : Option (Grid 12) := box12134_12_gram28_run0Rows.map Grid.ofRows
private theorem box12134_12_gram28_run0_eq : (box12134_12_gram27_left.bind (run row12134Orientation.signs 21 0x43b9b4a84398b3a7b794978184718193917497ba43bab3a7b794b39497bab79497839183817387a3a893)) = box12134_12_gram28_run0 := by decide +kernel

private theorem box12134_12_gram28_run : box12134_12_gram27_left.bind (run row12134Orientation.signs 21 0x43b9b4a84398b3a7b794978184718193917497ba43bab3a7b794b39497bab79497839183817387a3a893) = box12134_12_gram28_run0 :=
  box12134_12_gram28_run0_eq

def box12134_12_gram28 : Tree 12 := .close 21 0x43b9b4a84398b3a7b794978184718193917497ba43bab3a7b794b39497bab79497839183817387a3a893
private theorem box12134_12_gram28_checked : box12134_12_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram28_run (by decide +kernel)

private def box12134_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram27_right.bind (run row12134Orientation.signs 9 0x918390a3a07390317083817387a3a8938193))).map Grid.toRows)
private def box12134_12_gram29_run0 : Option (Grid 12) := box12134_12_gram29_run0Rows.map Grid.ofRows
private theorem box12134_12_gram29_run0_eq : (box12134_12_gram27_right.bind (run row12134Orientation.signs 9 0x918390a3a07390317083817387a3a8938193)) = box12134_12_gram29_run0 := by decide +kernel

private theorem box12134_12_gram29_run : box12134_12_gram27_right.bind (run row12134Orientation.signs 9 0x918390a3a07390317083817387a3a8938193) = box12134_12_gram29_run0 :=
  box12134_12_gram29_run0_eq

private def box12134_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram29_run0 0 0 9 10 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram29_left : Option (Grid 12) := box12134_12_gram29_leftRows.map Grid.ofRows
private theorem box12134_12_gram29_left_eq : splitChild? row12134Orientation.signs box12134_12_gram29_run0 0 0 9 10 (140339654262071) false = box12134_12_gram29_left := by decide +kernel

private def box12134_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram29_run0 0 0 9 10 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram29_right : Option (Grid 12) := box12134_12_gram29_rightRows.map Grid.ofRows
private theorem box12134_12_gram29_right_eq : splitChild? row12134Orientation.signs box12134_12_gram29_run0 0 0 9 10 (140339654262071) true = box12134_12_gram29_right := by decide +kernel

private def box12134_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram29_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9))).map Grid.toRows)
private def box12134_12_gram30_run0 : Option (Grid 12) := box12134_12_gram30_run0Rows.map Grid.ofRows
private theorem box12134_12_gram30_run0_eq : (box12134_12_gram29_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9)) = box12134_12_gram30_run0 := by decide +kernel

private theorem box12134_12_gram30_run : box12134_12_gram29_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9) = box12134_12_gram30_run0 :=
  box12134_12_gram30_run0_eq

def box12134_12_gram30 : Tree 12 := .close 8 0x943143b9b3a7b7949174978397bab4a9
private theorem box12134_12_gram30_checked : box12134_12_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram30_run (by decide +kernel)

private def box12134_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram29_right.bind (run row12134Orientation.signs 12 0x917497839183817387a1a871a89091a4a19487a3a093a890))).map Grid.toRows)
private def box12134_12_gram31_run0 : Option (Grid 12) := box12134_12_gram31_run0Rows.map Grid.ofRows
private theorem box12134_12_gram31_run0_eq : (box12134_12_gram29_right.bind (run row12134Orientation.signs 12 0x917497839183817387a1a871a89091a4a19487a3a093a890)) = box12134_12_gram31_run0 := by decide +kernel

private theorem box12134_12_gram31_run : box12134_12_gram29_right.bind (run row12134Orientation.signs 12 0x917497839183817387a1a871a89091a4a19487a3a093a890) = box12134_12_gram31_run0 :=
  box12134_12_gram31_run0_eq

def box12134_12_gram31 : Tree 12 := .close 12 0x917497839183817387a1a871a89091a4a19487a3a093a890
private theorem box12134_12_gram31_checked : box12134_12_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram31_run (by decide +kernel)

def box12134_12_gram29 : Tree 12 := .split 9 0x918390a3a07390317083817387a3a8938193 9 10 (140339654262071) box12134_12_gram30 box12134_12_gram31
private theorem box12134_12_gram29_checked : box12134_12_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram29_run box12134_12_gram29_left_eq box12134_12_gram29_right_eq box12134_12_gram30_checked box12134_12_gram31_checked

def box12134_12_gram27 : Tree 12 := .split 0 0x0 3 9 (94839057151026) box12134_12_gram28 box12134_12_gram29
private theorem box12134_12_gram27_checked : box12134_12_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram27_run box12134_12_gram27_left_eq box12134_12_gram27_right_eq box12134_12_gram28_checked box12134_12_gram29_checked

def box12134_12_gram25 : Tree 12 := .split 2 0x97bab4a9 3 10 (-155167810870296) box12134_12_gram26 box12134_12_gram27
private theorem box12134_12_gram25_checked : box12134_12_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram25_run box12134_12_gram25_left_eq box12134_12_gram25_right_eq box12134_12_gram26_checked box12134_12_gram27_checked

private def box12134_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram24_right.bind (run row12134Orientation.signs 17 0x9183817387a181a7a895a194917487a3819397ba95ba97a5a89595a491a4a39491a3))).map Grid.toRows)
private def box12134_12_gram32_run0 : Option (Grid 12) := box12134_12_gram32_run0Rows.map Grid.ofRows
private theorem box12134_12_gram32_run0_eq : (box12134_12_gram24_right.bind (run row12134Orientation.signs 17 0x9183817387a181a7a895a194917487a3819397ba95ba97a5a89595a491a4a39491a3)) = box12134_12_gram32_run0 := by decide +kernel

private theorem box12134_12_gram32_run : box12134_12_gram24_right.bind (run row12134Orientation.signs 17 0x9183817387a181a7a895a194917487a3819397ba95ba97a5a89595a491a4a39491a3) = box12134_12_gram32_run0 :=
  box12134_12_gram32_run0_eq

def box12134_12_gram32 : Tree 12 := .close 17 0x9183817387a181a7a895a194917487a3819397ba95ba97a5a89595a491a4a39491a3
private theorem box12134_12_gram32_checked : box12134_12_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram32_run (by decide +kernel)

def box12134_12_gram24 : Tree 12 := .split 1 0xa394 9 10 (163089952817594) box12134_12_gram25 box12134_12_gram32
private theorem box12134_12_gram24_checked : box12134_12_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram24_run box12134_12_gram24_left_eq box12134_12_gram24_right_eq box12134_12_gram25_checked box12134_12_gram32_checked

def box12134_12_gram18 : Tree 12 := .split 1 0x91a4 3 9 (72088758595503) box12134_12_gram19 box12134_12_gram24
private theorem box12134_12_gram18_checked : box12134_12_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram18_run box12134_12_gram18_left_eq box12134_12_gram18_right_eq box12134_12_gram19_checked box12134_12_gram24_checked

def box12134_12_gram2 : Tree 12 := .split 2 0x43a7a173 9 10 (117589355706549) box12134_12_gram3 box12134_12_gram18
theorem box12134_12_gram2_checked : box12134_12_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram2_run box12134_12_gram2_left_eq box12134_12_gram2_right_eq box12134_12_gram3_checked box12134_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
