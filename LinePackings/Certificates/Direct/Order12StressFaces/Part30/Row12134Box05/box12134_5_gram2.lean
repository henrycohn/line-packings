module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

/-! # Gram checks for row 12134 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173))).map Grid.toRows)
private def box12134_5_gram2_run0 : Option (Grid 12) := box12134_5_gram2_run0Rows.map Grid.ofRows
private theorem box12134_5_gram2_run0_eq : (box12134_5_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173)) = box12134_5_gram2_run0 := by decide +kernel

private theorem box12134_5_gram2_run : box12134_5_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173) = box12134_5_gram2_run0 :=
  box12134_5_gram2_run0_eq

private def box12134_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram2_run0 0 0 9 10 (112494026408898) false).map Grid.toRows)
private def box12134_5_gram2_left : Option (Grid 12) := box12134_5_gram2_leftRows.map Grid.ofRows
private theorem box12134_5_gram2_left_eq : splitChild? row12134Orientation.signs box12134_5_gram2_run0 0 0 9 10 (112494026408898) false = box12134_5_gram2_left := by decide +kernel

private def box12134_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram2_run0 0 0 9 10 (112494026408898) true).map Grid.toRows)
private def box12134_5_gram2_right : Option (Grid 12) := box12134_5_gram2_rightRows.map Grid.ofRows
private theorem box12134_5_gram2_right_eq : splitChild? row12134Orientation.signs box12134_5_gram2_run0 0 0 9 10 (112494026408898) true = box12134_5_gram2_right := by decide +kernel

private def box12134_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_5_gram3_run0 : Option (Grid 12) := box12134_5_gram3_run0Rows.map Grid.ofRows
private theorem box12134_5_gram3_run0_eq : (box12134_5_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_5_gram3_run0 := by decide +kernel

private theorem box12134_5_gram3_run : box12134_5_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_5_gram3_run0 :=
  box12134_5_gram3_run0_eq

private def box12134_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram3_run0 0 0 3 9 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram3_left : Option (Grid 12) := box12134_5_gram3_leftRows.map Grid.ofRows
private theorem box12134_5_gram3_left_eq : splitChild? row12134Orientation.signs box12134_5_gram3_run0 0 0 3 9 (65738790323292) false = box12134_5_gram3_left := by decide +kernel

private def box12134_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram3_run0 0 0 3 9 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram3_right : Option (Grid 12) := box12134_5_gram3_rightRows.map Grid.ofRows
private theorem box12134_5_gram3_right_eq : splitChild? row12134Orientation.signs box12134_5_gram3_run0 0 0 3 9 (65738790323292) true = box12134_5_gram3_right := by decide +kernel

private theorem box12134_5_gram4_run : box12134_5_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram3_left

private def box12134_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram3_left 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box12134_5_gram4_left : Option (Grid 12) := box12134_5_gram4_leftRows.map Grid.ofRows
private theorem box12134_5_gram4_left_eq : splitChild? row12134Orientation.signs box12134_5_gram3_left 0 0 3 10 (-159249262494504) false = box12134_5_gram4_left := by decide +kernel

private def box12134_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram3_left 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box12134_5_gram4_right : Option (Grid 12) := box12134_5_gram4_rightRows.map Grid.ofRows
private theorem box12134_5_gram4_right_eq : splitChild? row12134Orientation.signs box12134_5_gram3_left 0 0 3 10 (-159249262494504) true = box12134_5_gram4_right := by decide +kernel

private def box12134_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram4_left.bind (run row12134Orientation.signs 22 0x719491a7a173719491a7a173719491a7a173719491a7b79497837083a9439143b4a943a787a3a873a173a943))).map Grid.toRows)
private def box12134_5_gram5_run0 : Option (Grid 12) := box12134_5_gram5_run0Rows.map Grid.ofRows
private theorem box12134_5_gram5_run0_eq : (box12134_5_gram4_left.bind (run row12134Orientation.signs 22 0x719491a7a173719491a7a173719491a7a173719491a7b79497837083a9439143b4a943a787a3a873a173a943)) = box12134_5_gram5_run0 := by decide +kernel

private theorem box12134_5_gram5_run : box12134_5_gram4_left.bind (run row12134Orientation.signs 22 0x719491a7a173719491a7a173719491a7a173719491a7b79497837083a9439143b4a943a787a3a873a173a943) = box12134_5_gram5_run0 :=
  box12134_5_gram5_run0_eq

private def box12134_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram5_run0 0 0 9 10 (76378338645959) false).map Grid.toRows)
private def box12134_5_gram5_left : Option (Grid 12) := box12134_5_gram5_leftRows.map Grid.ofRows
private theorem box12134_5_gram5_left_eq : splitChild? row12134Orientation.signs box12134_5_gram5_run0 0 0 9 10 (76378338645959) false = box12134_5_gram5_left := by decide +kernel

private def box12134_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram5_run0 0 0 9 10 (76378338645959) true).map Grid.toRows)
private def box12134_5_gram5_right : Option (Grid 12) := box12134_5_gram5_rightRows.map Grid.ofRows
private theorem box12134_5_gram5_right_eq : splitChild? row12134Orientation.signs box12134_5_gram5_run0 0 0 9 10 (76378338645959) true = box12134_5_gram5_right := by decide +kernel

private def box12134_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram5_left.bind (run row12134Orientation.signs 3 0xa973974397a1))).map Grid.toRows)
private def box12134_5_gram6_run0 : Option (Grid 12) := box12134_5_gram6_run0Rows.map Grid.ofRows
private theorem box12134_5_gram6_run0_eq : (box12134_5_gram5_left.bind (run row12134Orientation.signs 3 0xa973974397a1)) = box12134_5_gram6_run0 := by decide +kernel

private theorem box12134_5_gram6_run : box12134_5_gram5_left.bind (run row12134Orientation.signs 3 0xa973974397a1) = box12134_5_gram6_run0 :=
  box12134_5_gram6_run0_eq

def box12134_5_gram6 : Tree 12 := .close 3 0xa973974397a1
private theorem box12134_5_gram6_checked : box12134_5_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram6_run (by decide +kernel)

private def box12134_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram5_right.bind (run row12134Orientation.signs 6 0x10737043403143b9b3a7a394))).map Grid.toRows)
private def box12134_5_gram7_run0 : Option (Grid 12) := box12134_5_gram7_run0Rows.map Grid.ofRows
private theorem box12134_5_gram7_run0_eq : (box12134_5_gram5_right.bind (run row12134Orientation.signs 6 0x10737043403143b9b3a7a394)) = box12134_5_gram7_run0 := by decide +kernel

private theorem box12134_5_gram7_run : box12134_5_gram5_right.bind (run row12134Orientation.signs 6 0x10737043403143b9b3a7a394) = box12134_5_gram7_run0 :=
  box12134_5_gram7_run0_eq

def box12134_5_gram7 : Tree 12 := .close 6 0x10737043403143b9b3a7a394
private theorem box12134_5_gram7_checked : box12134_5_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram7_run (by decide +kernel)

def box12134_5_gram5 : Tree 12 := .split 22 0x719491a7a173719491a7a173719491a7a173719491a7b79497837083a9439143b4a943a787a3a873a173a943 9 10 (76378338645959) box12134_5_gram6 box12134_5_gram7
private theorem box12134_5_gram5_checked : box12134_5_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram5_run box12134_5_gram5_left_eq box12134_5_gram5_right_eq box12134_5_gram6_checked box12134_5_gram7_checked

private def box12134_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_5_gram8_run0 : Option (Grid 12) := box12134_5_gram8_run0Rows.map Grid.ofRows
private theorem box12134_5_gram8_run0_eq : (box12134_5_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_5_gram8_run0 := by decide +kernel

private theorem box12134_5_gram8_run : box12134_5_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_5_gram8_run0 :=
  box12134_5_gram8_run0_eq

private def box12134_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram8_run0 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram8_left : Option (Grid 12) := box12134_5_gram8_leftRows.map Grid.ofRows
private theorem box12134_5_gram8_left_eq : splitChild? row12134Orientation.signs box12134_5_gram8_run0 0 0 9 10 (65738790323292) false = box12134_5_gram8_left := by decide +kernel

private def box12134_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram8_run0 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram8_right : Option (Grid 12) := box12134_5_gram8_rightRows.map Grid.ofRows
private theorem box12134_5_gram8_right_eq : splitChild? row12134Orientation.signs box12134_5_gram8_run0 0 0 9 10 (65738790323292) true = box12134_5_gram8_right := by decide +kernel

private def box12134_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram8_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_5_gram9_run0 : Option (Grid 12) := box12134_5_gram9_run0Rows.map Grid.ofRows
private theorem box12134_5_gram9_run0_eq : (box12134_5_gram8_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_5_gram9_run0 := by decide +kernel

private theorem box12134_5_gram9_run : box12134_5_gram8_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_5_gram9_run0 :=
  box12134_5_gram9_run0_eq

def box12134_5_gram9 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_5_gram9_checked : box12134_5_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram9_run (by decide +kernel)

private def box12134_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram8_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b7949783b4a987a3a893))).map Grid.toRows)
private def box12134_5_gram10_run0 : Option (Grid 12) := box12134_5_gram10_run0Rows.map Grid.ofRows
private theorem box12134_5_gram10_run0_eq : (box12134_5_gram8_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b7949783b4a987a3a893)) = box12134_5_gram10_run0 := by decide +kernel

private theorem box12134_5_gram10_run : box12134_5_gram8_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b7949783b4a987a3a893) = box12134_5_gram10_run0 :=
  box12134_5_gram10_run0_eq

def box12134_5_gram10 : Tree 12 := .close 8 0x304143b9b3a7b7949783b4a987a3a893
private theorem box12134_5_gram10_checked : box12134_5_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram10_run (by decide +kernel)

def box12134_5_gram8 : Tree 12 := .split 2 0x978387a3 9 10 (65738790323292) box12134_5_gram9 box12134_5_gram10
private theorem box12134_5_gram8_checked : box12134_5_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram8_run box12134_5_gram8_left_eq box12134_5_gram8_right_eq box12134_5_gram9_checked box12134_5_gram10_checked

def box12134_5_gram4 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box12134_5_gram5 box12134_5_gram8
private theorem box12134_5_gram4_checked : box12134_5_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram4_run box12134_5_gram4_left_eq box12134_5_gram4_right_eq box12134_5_gram5_checked box12134_5_gram8_checked

private theorem box12134_5_gram11_run : box12134_5_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram3_right

private def box12134_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram3_right 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box12134_5_gram11_left : Option (Grid 12) := box12134_5_gram11_leftRows.map Grid.ofRows
private theorem box12134_5_gram11_left_eq : splitChild? row12134Orientation.signs box12134_5_gram3_right 0 0 3 10 (-159249262494504) false = box12134_5_gram11_left := by decide +kernel

private def box12134_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram3_right 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box12134_5_gram11_right : Option (Grid 12) := box12134_5_gram11_rightRows.map Grid.ofRows
private theorem box12134_5_gram11_right_eq : splitChild? row12134Orientation.signs box12134_5_gram3_right 0 0 3 10 (-159249262494504) true = box12134_5_gram11_right := by decide +kernel

private def box12134_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram11_left.bind (run row12134Orientation.signs 11 0x7194918397438174978381738743849343a787a3a873))).map Grid.toRows)
private def box12134_5_gram12_run0 : Option (Grid 12) := box12134_5_gram12_run0Rows.map Grid.ofRows
private theorem box12134_5_gram12_run0_eq : (box12134_5_gram11_left.bind (run row12134Orientation.signs 11 0x7194918397438174978381738743849343a787a3a873)) = box12134_5_gram12_run0 := by decide +kernel

private theorem box12134_5_gram12_run : box12134_5_gram11_left.bind (run row12134Orientation.signs 11 0x7194918397438174978381738743849343a787a3a873) = box12134_5_gram12_run0 :=
  box12134_5_gram12_run0_eq

def box12134_5_gram12 : Tree 12 := .close 11 0x7194918397438174978381738743849343a787a3a873
private theorem box12134_5_gram12_checked : box12134_5_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram12_run (by decide +kernel)

private def box12134_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram11_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_5_gram13_run0 : Option (Grid 12) := box12134_5_gram13_run0Rows.map Grid.ofRows
private theorem box12134_5_gram13_run0_eq : (box12134_5_gram11_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_5_gram13_run0 := by decide +kernel

private theorem box12134_5_gram13_run : box12134_5_gram11_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_5_gram13_run0 :=
  box12134_5_gram13_run0_eq

private def box12134_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram13_run0 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram13_left : Option (Grid 12) := box12134_5_gram13_leftRows.map Grid.ofRows
private theorem box12134_5_gram13_left_eq : splitChild? row12134Orientation.signs box12134_5_gram13_run0 0 0 9 10 (65738790323292) false = box12134_5_gram13_left := by decide +kernel

private def box12134_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram13_run0 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram13_right : Option (Grid 12) := box12134_5_gram13_rightRows.map Grid.ofRows
private theorem box12134_5_gram13_right_eq : splitChild? row12134Orientation.signs box12134_5_gram13_run0 0 0 9 10 (65738790323292) true = box12134_5_gram13_right := by decide +kernel

private def box12134_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram13_left.bind (run row12134Orientation.signs 5 0x97a3978393a7a39797a4))).map Grid.toRows)
private def box12134_5_gram14_run0 : Option (Grid 12) := box12134_5_gram14_run0Rows.map Grid.ofRows
private theorem box12134_5_gram14_run0_eq : (box12134_5_gram13_left.bind (run row12134Orientation.signs 5 0x97a3978393a7a39797a4)) = box12134_5_gram14_run0 := by decide +kernel

private theorem box12134_5_gram14_run : box12134_5_gram13_left.bind (run row12134Orientation.signs 5 0x97a3978393a7a39797a4) = box12134_5_gram14_run0 :=
  box12134_5_gram14_run0_eq

def box12134_5_gram14 : Tree 12 := .close 5 0x97a3978393a7a39797a4
private theorem box12134_5_gram14_checked : box12134_5_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram14_run (by decide +kernel)

private def box12134_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram13_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_5_gram15_run0 : Option (Grid 12) := box12134_5_gram15_run0Rows.map Grid.ofRows
private theorem box12134_5_gram15_run0_eq : (box12134_5_gram13_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_5_gram15_run0 := by decide +kernel

private theorem box12134_5_gram15_run : box12134_5_gram13_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_5_gram15_run0 :=
  box12134_5_gram15_run0_eq

private def box12134_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram15_run0 0 0 3 9 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram15_left : Option (Grid 12) := box12134_5_gram15_leftRows.map Grid.ofRows
private theorem box12134_5_gram15_left_eq : splitChild? row12134Orientation.signs box12134_5_gram15_run0 0 0 3 9 (89116408366095) false = box12134_5_gram15_left := by decide +kernel

private def box12134_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram15_run0 0 0 3 9 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram15_right : Option (Grid 12) := box12134_5_gram15_rightRows.map Grid.ofRows
private theorem box12134_5_gram15_right_eq : splitChild? row12134Orientation.signs box12134_5_gram15_run0 0 0 3 9 (89116408366095) true = box12134_5_gram15_right := by decide +kernel

private def box12134_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram15_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_5_gram16_run0 : Option (Grid 12) := box12134_5_gram16_run0Rows.map Grid.ofRows
private theorem box12134_5_gram16_run0_eq : (box12134_5_gram15_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_5_gram16_run0 := by decide +kernel

private theorem box12134_5_gram16_run : box12134_5_gram15_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_5_gram16_run0 :=
  box12134_5_gram16_run0_eq

def box12134_5_gram16 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_5_gram16_checked : box12134_5_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram16_run (by decide +kernel)

private theorem box12134_5_gram17_run : box12134_5_gram15_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram15_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram15_right

private def box12134_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram15_right 0 0 3 10 (-135871644451701) false).map Grid.toRows)
private def box12134_5_gram17_left : Option (Grid 12) := box12134_5_gram17_leftRows.map Grid.ofRows
private theorem box12134_5_gram17_left_eq : splitChild? row12134Orientation.signs box12134_5_gram15_right 0 0 3 10 (-135871644451701) false = box12134_5_gram17_left := by decide +kernel

private def box12134_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram15_right 0 0 3 10 (-135871644451701) true).map Grid.toRows)
private def box12134_5_gram17_right : Option (Grid 12) := box12134_5_gram17_rightRows.map Grid.ofRows
private theorem box12134_5_gram17_right_eq : splitChild? row12134Orientation.signs box12134_5_gram15_right 0 0 3 10 (-135871644451701) true = box12134_5_gram17_right := by decide +kernel

private def box12134_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram17_left.bind (run row12134Orientation.signs 8 0x7194917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_5_gram18_run0 : Option (Grid 12) := box12134_5_gram18_run0Rows.map Grid.ofRows
private theorem box12134_5_gram18_run0_eq : (box12134_5_gram17_left.bind (run row12134Orientation.signs 8 0x7194917497a397839183817387a3a893)) = box12134_5_gram18_run0 := by decide +kernel

private theorem box12134_5_gram18_run : box12134_5_gram17_left.bind (run row12134Orientation.signs 8 0x7194917497a397839183817387a3a893) = box12134_5_gram18_run0 :=
  box12134_5_gram18_run0_eq

def box12134_5_gram18 : Tree 12 := .close 8 0x7194917497a397839183817387a3a893
private theorem box12134_5_gram18_checked : box12134_5_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram18_run (by decide +kernel)

private def box12134_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram17_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_5_gram19_run0 : Option (Grid 12) := box12134_5_gram19_run0Rows.map Grid.ofRows
private theorem box12134_5_gram19_run0_eq : (box12134_5_gram17_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_5_gram19_run0 := by decide +kernel

private theorem box12134_5_gram19_run : box12134_5_gram17_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_5_gram19_run0 :=
  box12134_5_gram19_run0_eq

def box12134_5_gram19 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_5_gram19_checked : box12134_5_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram19_run (by decide +kernel)

def box12134_5_gram17 : Tree 12 := .split 0 0x0 3 10 (-135871644451701) box12134_5_gram18 box12134_5_gram19
private theorem box12134_5_gram17_checked : box12134_5_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram17_run box12134_5_gram17_left_eq box12134_5_gram17_right_eq box12134_5_gram18_checked box12134_5_gram19_checked

def box12134_5_gram15 : Tree 12 := .split 1 0xb4a9 3 9 (89116408366095) box12134_5_gram16 box12134_5_gram17
private theorem box12134_5_gram15_checked : box12134_5_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram15_run box12134_5_gram15_left_eq box12134_5_gram15_right_eq box12134_5_gram16_checked box12134_5_gram17_checked

def box12134_5_gram13 : Tree 12 := .split 2 0x978387a3 9 10 (65738790323292) box12134_5_gram14 box12134_5_gram15
private theorem box12134_5_gram13_checked : box12134_5_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram13_run box12134_5_gram13_left_eq box12134_5_gram13_right_eq box12134_5_gram14_checked box12134_5_gram15_checked

def box12134_5_gram11 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box12134_5_gram12 box12134_5_gram13
private theorem box12134_5_gram11_checked : box12134_5_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram11_run box12134_5_gram11_left_eq box12134_5_gram11_right_eq box12134_5_gram12_checked box12134_5_gram13_checked

def box12134_5_gram3 : Tree 12 := .split 1 0x97a4 3 9 (65738790323292) box12134_5_gram4 box12134_5_gram11
private theorem box12134_5_gram3_checked : box12134_5_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram3_run box12134_5_gram3_left_eq box12134_5_gram3_right_eq box12134_5_gram4_checked box12134_5_gram11_checked

private def box12134_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_5_gram20_run0 : Option (Grid 12) := box12134_5_gram20_run0Rows.map Grid.ofRows
private theorem box12134_5_gram20_run0_eq : (box12134_5_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_5_gram20_run0 := by decide +kernel

private theorem box12134_5_gram20_run : box12134_5_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_5_gram20_run0 :=
  box12134_5_gram20_run0_eq

private def box12134_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram20_run0 0 0 3 9 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram20_left : Option (Grid 12) := box12134_5_gram20_leftRows.map Grid.ofRows
private theorem box12134_5_gram20_left_eq : splitChild? row12134Orientation.signs box12134_5_gram20_run0 0 0 3 9 (65738790323292) false = box12134_5_gram20_left := by decide +kernel

private def box12134_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram20_run0 0 0 3 9 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram20_right : Option (Grid 12) := box12134_5_gram20_rightRows.map Grid.ofRows
private theorem box12134_5_gram20_right_eq : splitChild? row12134Orientation.signs box12134_5_gram20_run0 0 0 3 9 (65738790323292) true = box12134_5_gram20_right := by decide +kernel

private theorem box12134_5_gram21_run : box12134_5_gram20_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram20_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram20_left

private def box12134_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram20_left 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box12134_5_gram21_left : Option (Grid 12) := box12134_5_gram21_leftRows.map Grid.ofRows
private theorem box12134_5_gram21_left_eq : splitChild? row12134Orientation.signs box12134_5_gram20_left 0 0 3 10 (-159249262494504) false = box12134_5_gram21_left := by decide +kernel

private def box12134_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram20_left 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box12134_5_gram21_right : Option (Grid 12) := box12134_5_gram21_rightRows.map Grid.ofRows
private theorem box12134_5_gram21_right_eq : splitChild? row12134Orientation.signs box12134_5_gram20_left 0 0 3 10 (-159249262494504) true = box12134_5_gram21_right := by decide +kernel

private def box12134_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram21_left.bind (run row12134Orientation.signs 13 0x30747043403143104073708387a3a873a894a3948493403143a7))).map Grid.toRows)
private def box12134_5_gram22_run0 : Option (Grid 12) := box12134_5_gram22_run0Rows.map Grid.ofRows
private theorem box12134_5_gram22_run0_eq : (box12134_5_gram21_left.bind (run row12134Orientation.signs 13 0x30747043403143104073708387a3a873a894a3948493403143a7)) = box12134_5_gram22_run0 := by decide +kernel

private theorem box12134_5_gram22_run : box12134_5_gram21_left.bind (run row12134Orientation.signs 13 0x30747043403143104073708387a3a873a894a3948493403143a7) = box12134_5_gram22_run0 :=
  box12134_5_gram22_run0_eq

def box12134_5_gram22 : Tree 12 := .close 13 0x30747043403143104073708387a3a873a894a3948493403143a7
private theorem box12134_5_gram22_checked : box12134_5_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram22_run (by decide +kernel)

private theorem box12134_5_gram23_run : box12134_5_gram21_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram21_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram21_right

private def box12134_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram21_right 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram23_left : Option (Grid 12) := box12134_5_gram23_leftRows.map Grid.ofRows
private theorem box12134_5_gram23_left_eq : splitChild? row12134Orientation.signs box12134_5_gram21_right 0 0 9 10 (159249262494504) false = box12134_5_gram23_left := by decide +kernel

private def box12134_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram21_right 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram23_right : Option (Grid 12) := box12134_5_gram23_rightRows.map Grid.ofRows
private theorem box12134_5_gram23_right_eq : splitChild? row12134Orientation.signs box12134_5_gram21_right 0 0 9 10 (159249262494504) true = box12134_5_gram23_right := by decide +kernel

private def box12134_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram23_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_5_gram24_run0 : Option (Grid 12) := box12134_5_gram24_run0Rows.map Grid.ofRows
private theorem box12134_5_gram24_run0_eq : (box12134_5_gram23_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_5_gram24_run0 := by decide +kernel

private theorem box12134_5_gram24_run : box12134_5_gram23_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_5_gram24_run0 :=
  box12134_5_gram24_run0_eq

private def box12134_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram24_run0 0 0 3 9 (42361172280489) false).map Grid.toRows)
private def box12134_5_gram24_left : Option (Grid 12) := box12134_5_gram24_leftRows.map Grid.ofRows
private theorem box12134_5_gram24_left_eq : splitChild? row12134Orientation.signs box12134_5_gram24_run0 0 0 3 9 (42361172280489) false = box12134_5_gram24_left := by decide +kernel

private def box12134_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram24_run0 0 0 3 9 (42361172280489) true).map Grid.toRows)
private def box12134_5_gram24_right : Option (Grid 12) := box12134_5_gram24_rightRows.map Grid.ofRows
private theorem box12134_5_gram24_right_eq : splitChild? row12134Orientation.signs box12134_5_gram24_run0 0 0 3 9 (42361172280489) true = box12134_5_gram24_right := by decide +kernel

private def box12134_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram24_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_5_gram25_run0 : Option (Grid 12) := box12134_5_gram25_run0Rows.map Grid.ofRows
private theorem box12134_5_gram25_run0_eq : (box12134_5_gram24_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_5_gram25_run0 := by decide +kernel

private theorem box12134_5_gram25_run : box12134_5_gram24_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_5_gram25_run0 :=
  box12134_5_gram25_run0_eq

private def box12134_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram25_run0 0 0 3 10 (-135871644451701) false).map Grid.toRows)
private def box12134_5_gram25_left : Option (Grid 12) := box12134_5_gram25_leftRows.map Grid.ofRows
private theorem box12134_5_gram25_left_eq : splitChild? row12134Orientation.signs box12134_5_gram25_run0 0 0 3 10 (-135871644451701) false = box12134_5_gram25_left := by decide +kernel

private def box12134_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram25_run0 0 0 3 10 (-135871644451701) true).map Grid.toRows)
private def box12134_5_gram25_right : Option (Grid 12) := box12134_5_gram25_rightRows.map Grid.ofRows
private theorem box12134_5_gram25_right_eq : splitChild? row12134Orientation.signs box12134_5_gram25_run0 0 0 3 10 (-135871644451701) true = box12134_5_gram25_right := by decide +kernel

private def box12134_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram25_left.bind (run row12134Orientation.signs 2 0xa39797a3))).map Grid.toRows)
private def box12134_5_gram26_run0 : Option (Grid 12) := box12134_5_gram26_run0Rows.map Grid.ofRows
private theorem box12134_5_gram26_run0_eq : (box12134_5_gram25_left.bind (run row12134Orientation.signs 2 0xa39797a3)) = box12134_5_gram26_run0 := by decide +kernel

private theorem box12134_5_gram26_run : box12134_5_gram25_left.bind (run row12134Orientation.signs 2 0xa39797a3) = box12134_5_gram26_run0 :=
  box12134_5_gram26_run0_eq

def box12134_5_gram26 : Tree 12 := .close 2 0xa39797a3
private theorem box12134_5_gram26_checked : box12134_5_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram26_run (by decide +kernel)

private def box12134_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram25_right.bind (run row12134Orientation.signs 2 0xa39797a3))).map Grid.toRows)
private def box12134_5_gram27_run0 : Option (Grid 12) := box12134_5_gram27_run0Rows.map Grid.ofRows
private theorem box12134_5_gram27_run0_eq : (box12134_5_gram25_right.bind (run row12134Orientation.signs 2 0xa39797a3)) = box12134_5_gram27_run0 := by decide +kernel

private theorem box12134_5_gram27_run : box12134_5_gram25_right.bind (run row12134Orientation.signs 2 0xa39797a3) = box12134_5_gram27_run0 :=
  box12134_5_gram27_run0_eq

def box12134_5_gram27 : Tree 12 := .close 2 0xa39797a3
private theorem box12134_5_gram27_checked : box12134_5_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram27_run (by decide +kernel)

def box12134_5_gram25 : Tree 12 := .split 3 0x978387a3a893 3 10 (-135871644451701) box12134_5_gram26 box12134_5_gram27
private theorem box12134_5_gram25_checked : box12134_5_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram25_run box12134_5_gram25_left_eq box12134_5_gram25_right_eq box12134_5_gram26_checked box12134_5_gram27_checked

private theorem box12134_5_gram28_run : box12134_5_gram24_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram24_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram24_right

private def box12134_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram24_right 0 0 3 10 (-135871644451701) false).map Grid.toRows)
private def box12134_5_gram28_left : Option (Grid 12) := box12134_5_gram28_leftRows.map Grid.ofRows
private theorem box12134_5_gram28_left_eq : splitChild? row12134Orientation.signs box12134_5_gram24_right 0 0 3 10 (-135871644451701) false = box12134_5_gram28_left := by decide +kernel

private def box12134_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram24_right 0 0 3 10 (-135871644451701) true).map Grid.toRows)
private def box12134_5_gram28_right : Option (Grid 12) := box12134_5_gram28_rightRows.map Grid.ofRows
private theorem box12134_5_gram28_right_eq : splitChild? row12134Orientation.signs box12134_5_gram24_right 0 0 3 10 (-135871644451701) true = box12134_5_gram28_right := by decide +kernel

private def box12134_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram28_left.bind (run row12134Orientation.signs 13 0xa19791a4a1949174a973974193a791a797a3978387a3a893a173))).map Grid.toRows)
private def box12134_5_gram29_run0 : Option (Grid 12) := box12134_5_gram29_run0Rows.map Grid.ofRows
private theorem box12134_5_gram29_run0_eq : (box12134_5_gram28_left.bind (run row12134Orientation.signs 13 0xa19791a4a1949174a973974193a791a797a3978387a3a893a173)) = box12134_5_gram29_run0 := by decide +kernel

private theorem box12134_5_gram29_run : box12134_5_gram28_left.bind (run row12134Orientation.signs 13 0xa19791a4a1949174a973974193a791a797a3978387a3a893a173) = box12134_5_gram29_run0 :=
  box12134_5_gram29_run0_eq

def box12134_5_gram29 : Tree 12 := .close 13 0xa19791a4a1949174a973974193a791a797a3978387a3a893a173
private theorem box12134_5_gram29_checked : box12134_5_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram29_run (by decide +kernel)

private def box12134_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram28_right.bind (run row12134Orientation.signs 12 0xa3b9b3a9b394a97343bab3a793a7b39497a3978387a3a893))).map Grid.toRows)
private def box12134_5_gram30_run0 : Option (Grid 12) := box12134_5_gram30_run0Rows.map Grid.ofRows
private theorem box12134_5_gram30_run0_eq : (box12134_5_gram28_right.bind (run row12134Orientation.signs 12 0xa3b9b3a9b394a97343bab3a793a7b39497a3978387a3a893)) = box12134_5_gram30_run0 := by decide +kernel

private theorem box12134_5_gram30_run : box12134_5_gram28_right.bind (run row12134Orientation.signs 12 0xa3b9b3a9b394a97343bab3a793a7b39497a3978387a3a893) = box12134_5_gram30_run0 :=
  box12134_5_gram30_run0_eq

def box12134_5_gram30 : Tree 12 := .close 12 0xa3b9b3a9b394a97343bab3a793a7b39497a3978387a3a893
private theorem box12134_5_gram30_checked : box12134_5_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram30_run (by decide +kernel)

def box12134_5_gram28 : Tree 12 := .split 0 0x0 3 10 (-135871644451701) box12134_5_gram29 box12134_5_gram30
private theorem box12134_5_gram28_checked : box12134_5_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram28_run box12134_5_gram28_left_eq box12134_5_gram28_right_eq box12134_5_gram29_checked box12134_5_gram30_checked

def box12134_5_gram24 : Tree 12 := .split 2 0x97bab4a9 3 9 (42361172280489) box12134_5_gram25 box12134_5_gram28
private theorem box12134_5_gram24_checked : box12134_5_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram24_run box12134_5_gram24_left_eq box12134_5_gram24_right_eq box12134_5_gram25_checked box12134_5_gram28_checked

private def box12134_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram23_right.bind (run row12134Orientation.signs 32 0xb3a7b395b75475a3b493958043ba54b953b9b398b3a7b895b495b76575919031958091745183903197ba5398b76575b491749783817397ba95ba54ba54b9b4a991a487a3a893))).map Grid.toRows)
private def box12134_5_gram31_run0 : Option (Grid 12) := box12134_5_gram31_run0Rows.map Grid.ofRows
private theorem box12134_5_gram31_run0_eq : (box12134_5_gram23_right.bind (run row12134Orientation.signs 32 0xb3a7b395b75475a3b493958043ba54b953b9b398b3a7b895b495b76575919031958091745183903197ba5398b76575b491749783817397ba95ba54ba54b9b4a991a487a3a893)) = box12134_5_gram31_run0 := by decide +kernel

private def box12134_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram31_run0.bind (run row12134Orientation.signs 3 0xb3a7b395b754))).map Grid.toRows)
private def box12134_5_gram31_run32 : Option (Grid 12) := box12134_5_gram31_run32Rows.map Grid.ofRows
private theorem box12134_5_gram31_run32_eq : (box12134_5_gram31_run0.bind (run row12134Orientation.signs 3 0xb3a7b395b754)) = box12134_5_gram31_run32 := by decide +kernel

private theorem box12134_5_gram31_run : box12134_5_gram23_right.bind (run row12134Orientation.signs 35 0xb3a7b395b75475a3b493958043ba54b953b9b398b3a7b895b495b76575919031958091745183903197ba5398b76575b491749783817397ba95ba54ba54b9b4a991a487a3a893) = box12134_5_gram31_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0xb3a7b395b75475a3b493958043ba54b953b9b398b3a7b895b495b76575919031958091745183903197ba5398b76575b491749783817397ba95ba54ba54b9b4a991a487a3a893 box12134_5_gram31_run0_eq (box12134_5_gram31_run32_eq)

def box12134_5_gram31 : Tree 12 := .close 35 0xb3a7b395b75475a3b493958043ba54b953b9b398b3a7b895b495b76575919031958091745183903197ba5398b76575b491749783817397ba95ba54ba54b9b4a991a487a3a893
private theorem box12134_5_gram31_checked : box12134_5_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram31_run (by decide +kernel)

def box12134_5_gram23 : Tree 12 := .split 0 0x0 9 10 (159249262494504) box12134_5_gram24 box12134_5_gram31
private theorem box12134_5_gram23_checked : box12134_5_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram23_run box12134_5_gram23_left_eq box12134_5_gram23_right_eq box12134_5_gram24_checked box12134_5_gram31_checked

def box12134_5_gram21 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box12134_5_gram22 box12134_5_gram23
private theorem box12134_5_gram21_checked : box12134_5_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram21_run box12134_5_gram21_left_eq box12134_5_gram21_right_eq box12134_5_gram22_checked box12134_5_gram23_checked

private def box12134_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram20_right.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_5_gram32_run0 : Option (Grid 12) := box12134_5_gram32_run0Rows.map Grid.ofRows
private theorem box12134_5_gram32_run0_eq : (box12134_5_gram20_right.bind (run row12134Orientation.signs 1 0xa394)) = box12134_5_gram32_run0 := by decide +kernel

private theorem box12134_5_gram32_run : box12134_5_gram20_right.bind (run row12134Orientation.signs 1 0xa394) = box12134_5_gram32_run0 :=
  box12134_5_gram32_run0_eq

private def box12134_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram32_run0 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram32_left : Option (Grid 12) := box12134_5_gram32_leftRows.map Grid.ofRows
private theorem box12134_5_gram32_left_eq : splitChild? row12134Orientation.signs box12134_5_gram32_run0 0 0 9 10 (159249262494504) false = box12134_5_gram32_left := by decide +kernel

private def box12134_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram32_run0 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram32_right : Option (Grid 12) := box12134_5_gram32_rightRows.map Grid.ofRows
private theorem box12134_5_gram32_right_eq : splitChild? row12134Orientation.signs box12134_5_gram32_run0 0 0 9 10 (159249262494504) true = box12134_5_gram32_right := by decide +kernel

private def box12134_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram32_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_5_gram33_run0 : Option (Grid 12) := box12134_5_gram33_run0Rows.map Grid.ofRows
private theorem box12134_5_gram33_run0_eq : (box12134_5_gram32_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_5_gram33_run0 := by decide +kernel

private theorem box12134_5_gram33_run : box12134_5_gram32_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_5_gram33_run0 :=
  box12134_5_gram33_run0_eq

private def box12134_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram33_run0 0 0 3 10 (-157583819254931) false).map Grid.toRows)
private def box12134_5_gram33_left : Option (Grid 12) := box12134_5_gram33_leftRows.map Grid.ofRows
private theorem box12134_5_gram33_left_eq : splitChild? row12134Orientation.signs box12134_5_gram33_run0 0 0 3 10 (-157583819254931) false = box12134_5_gram33_left := by decide +kernel

private def box12134_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram33_run0 0 0 3 10 (-157583819254931) true).map Grid.toRows)
private def box12134_5_gram33_right : Option (Grid 12) := box12134_5_gram33_rightRows.map Grid.ofRows
private theorem box12134_5_gram33_right_eq : splitChild? row12134Orientation.signs box12134_5_gram33_run0 0 0 3 10 (-157583819254931) true = box12134_5_gram33_right := by decide +kernel

private def box12134_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram33_left.bind (run row12134Orientation.signs 13 0x30744073704340314310407370848493403143a787a3a893a873))).map Grid.toRows)
private def box12134_5_gram34_run0 : Option (Grid 12) := box12134_5_gram34_run0Rows.map Grid.ofRows
private theorem box12134_5_gram34_run0_eq : (box12134_5_gram33_left.bind (run row12134Orientation.signs 13 0x30744073704340314310407370848493403143a787a3a893a873)) = box12134_5_gram34_run0 := by decide +kernel

private theorem box12134_5_gram34_run : box12134_5_gram33_left.bind (run row12134Orientation.signs 13 0x30744073704340314310407370848493403143a787a3a893a873) = box12134_5_gram34_run0 :=
  box12134_5_gram34_run0_eq

def box12134_5_gram34 : Tree 12 := .close 13 0x30744073704340314310407370848493403143a787a3a893a873
private theorem box12134_5_gram34_checked : box12134_5_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram34_run (by decide +kernel)

private def box12134_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram33_right.bind (run row12134Orientation.signs 7 0x43bab39443bab39443bab394b3a7))).map Grid.toRows)
private def box12134_5_gram35_run0 : Option (Grid 12) := box12134_5_gram35_run0Rows.map Grid.ofRows
private theorem box12134_5_gram35_run0_eq : (box12134_5_gram33_right.bind (run row12134Orientation.signs 7 0x43bab39443bab39443bab394b3a7)) = box12134_5_gram35_run0 := by decide +kernel

private theorem box12134_5_gram35_run : box12134_5_gram33_right.bind (run row12134Orientation.signs 7 0x43bab39443bab39443bab394b3a7) = box12134_5_gram35_run0 :=
  box12134_5_gram35_run0_eq

private def box12134_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram35_run0 0 0 3 9 (89116408366095) false).map Grid.toRows)
private def box12134_5_gram35_left : Option (Grid 12) := box12134_5_gram35_leftRows.map Grid.ofRows
private theorem box12134_5_gram35_left_eq : splitChild? row12134Orientation.signs box12134_5_gram35_run0 0 0 3 9 (89116408366095) false = box12134_5_gram35_left := by decide +kernel

private def box12134_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram35_run0 0 0 3 9 (89116408366095) true).map Grid.toRows)
private def box12134_5_gram35_right : Option (Grid 12) := box12134_5_gram35_rightRows.map Grid.ofRows
private theorem box12134_5_gram35_right_eq : splitChild? row12134Orientation.signs box12134_5_gram35_run0 0 0 3 9 (89116408366095) true = box12134_5_gram35_right := by decide +kernel

private def box12134_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram35_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_5_gram36_run0 : Option (Grid 12) := box12134_5_gram36_run0Rows.map Grid.ofRows
private theorem box12134_5_gram36_run0_eq : (box12134_5_gram35_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_5_gram36_run0 := by decide +kernel

private theorem box12134_5_gram36_run : box12134_5_gram35_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_5_gram36_run0 :=
  box12134_5_gram36_run0_eq

private def box12134_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram36_run0 0 0 9 10 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram36_left : Option (Grid 12) := box12134_5_gram36_leftRows.map Grid.ofRows
private theorem box12134_5_gram36_left_eq : splitChild? row12134Orientation.signs box12134_5_gram36_run0 0 0 9 10 (135871644451701) false = box12134_5_gram36_left := by decide +kernel

private def box12134_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram36_run0 0 0 9 10 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram36_right : Option (Grid 12) := box12134_5_gram36_rightRows.map Grid.ofRows
private theorem box12134_5_gram36_right_eq : splitChild? row12134Orientation.signs box12134_5_gram36_run0 0 0 9 10 (135871644451701) true = box12134_5_gram36_right := by decide +kernel

private def box12134_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram36_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9))).map Grid.toRows)
private def box12134_5_gram37_run0 : Option (Grid 12) := box12134_5_gram37_run0Rows.map Grid.ofRows
private theorem box12134_5_gram37_run0_eq : (box12134_5_gram36_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9)) = box12134_5_gram37_run0 := by decide +kernel

private theorem box12134_5_gram37_run : box12134_5_gram36_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9) = box12134_5_gram37_run0 :=
  box12134_5_gram37_run0_eq

def box12134_5_gram37 : Tree 12 := .close 6 0xb3a9b3a7b794b39443bab4a9
private theorem box12134_5_gram37_checked : box12134_5_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram37_run (by decide +kernel)

private def box12134_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram36_right.bind (run row12134Orientation.signs 7 0x43b9b3a7b7949783b4a987a3a893))).map Grid.toRows)
private def box12134_5_gram38_run0 : Option (Grid 12) := box12134_5_gram38_run0Rows.map Grid.ofRows
private theorem box12134_5_gram38_run0_eq : (box12134_5_gram36_right.bind (run row12134Orientation.signs 7 0x43b9b3a7b7949783b4a987a3a893)) = box12134_5_gram38_run0 := by decide +kernel

private theorem box12134_5_gram38_run : box12134_5_gram36_right.bind (run row12134Orientation.signs 7 0x43b9b3a7b7949783b4a987a3a893) = box12134_5_gram38_run0 :=
  box12134_5_gram38_run0_eq

def box12134_5_gram38 : Tree 12 := .close 7 0x43b9b3a7b7949783b4a987a3a893
private theorem box12134_5_gram38_checked : box12134_5_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram38_run (by decide +kernel)

def box12134_5_gram36 : Tree 12 := .split 3 0x978387a3a893 9 10 (135871644451701) box12134_5_gram37 box12134_5_gram38
private theorem box12134_5_gram36_checked : box12134_5_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram36_run box12134_5_gram36_left_eq box12134_5_gram36_right_eq box12134_5_gram37_checked box12134_5_gram38_checked

private def box12134_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram35_right.bind (run row12134Orientation.signs 32 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3849397839183a8738173874143bab39487a3a8738173874187a38493a8738173874143bab39487a38493a873874143bab3948493817343bab39487a3a8938193))).map Grid.toRows)
private def box12134_5_gram39_run0 : Option (Grid 12) := box12134_5_gram39_run0Rows.map Grid.ofRows
private theorem box12134_5_gram39_run0_eq : (box12134_5_gram35_right.bind (run row12134Orientation.signs 32 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3849397839183a8738173874143bab39487a3a8738173874187a38493a8738173874143bab39487a38493a873874143bab3948493817343bab39487a3a8938193)) = box12134_5_gram39_run0 := by decide +kernel

private def box12134_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram39_run0.bind (run row12134Orientation.signs 32 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3))).map Grid.toRows)
private def box12134_5_gram39_run32 : Option (Grid 12) := box12134_5_gram39_run32Rows.map Grid.ofRows
private theorem box12134_5_gram39_run32_eq : (box12134_5_gram39_run0.bind (run row12134Orientation.signs 32 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3)) = box12134_5_gram39_run32 := by decide +kernel

private def box12134_5_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram39_run32.bind (run row12134Orientation.signs 16 0x74b981a7a194719491748793974191a7a1949783918381738741719487a39783))).map Grid.toRows)
private def box12134_5_gram39_run64 : Option (Grid 12) := box12134_5_gram39_run64Rows.map Grid.ofRows
private theorem box12134_5_gram39_run64_eq : (box12134_5_gram39_run32.bind (run row12134Orientation.signs 16 0x74b981a7a194719491748793974191a7a1949783918381738741719487a39783)) = box12134_5_gram39_run64 := by decide +kernel

private theorem box12134_5_gram39_run : box12134_5_gram35_right.bind (run row12134Orientation.signs 80 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3849397839183a8738173874143bab39487a3a8738173874187a38493a8738173874143bab39487a38493a873874143bab3948493817343bab39487a3a8938193) = box12134_5_gram39_run64 :=
  run_from_eq row12134Orientation.signs 32 48 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3849397839183a8738173874143bab39487a3a8738173874187a38493a8738173874143bab39487a38493a873874143bab3948493817343bab39487a3a8938193 box12134_5_gram39_run0_eq (run_from_eq row12134Orientation.signs 32 16 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3 box12134_5_gram39_run32_eq (box12134_5_gram39_run64_eq))

private def box12134_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram39_run64 0 0 9 10 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram39_left : Option (Grid 12) := box12134_5_gram39_leftRows.map Grid.ofRows
private theorem box12134_5_gram39_left_eq : splitChild? row12134Orientation.signs box12134_5_gram39_run64 0 0 9 10 (135871644451701) false = box12134_5_gram39_left := by decide +kernel

private def box12134_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram39_run64 0 0 9 10 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram39_right : Option (Grid 12) := box12134_5_gram39_rightRows.map Grid.ofRows
private theorem box12134_5_gram39_right_eq : splitChild? row12134Orientation.signs box12134_5_gram39_run64 0 0 9 10 (135871644451701) true = box12134_5_gram39_right := by decide +kernel

private def box12134_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram39_left.bind (run row12134Orientation.signs 2 0x87418731))).map Grid.toRows)
private def box12134_5_gram40_run0 : Option (Grid 12) := box12134_5_gram40_run0Rows.map Grid.ofRows
private theorem box12134_5_gram40_run0_eq : (box12134_5_gram39_left.bind (run row12134Orientation.signs 2 0x87418731)) = box12134_5_gram40_run0 := by decide +kernel

private theorem box12134_5_gram40_run : box12134_5_gram39_left.bind (run row12134Orientation.signs 2 0x87418731) = box12134_5_gram40_run0 :=
  box12134_5_gram40_run0_eq

def box12134_5_gram40 : Tree 12 := .close 2 0x87418731
private theorem box12134_5_gram40_checked : box12134_5_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram40_run (by decide +kernel)

private def box12134_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram39_right.bind (run row12134Orientation.signs 2 0x87418731))).map Grid.toRows)
private def box12134_5_gram41_run0 : Option (Grid 12) := box12134_5_gram41_run0Rows.map Grid.ofRows
private theorem box12134_5_gram41_run0_eq : (box12134_5_gram39_right.bind (run row12134Orientation.signs 2 0x87418731)) = box12134_5_gram41_run0 := by decide +kernel

private theorem box12134_5_gram41_run : box12134_5_gram39_right.bind (run row12134Orientation.signs 2 0x87418731) = box12134_5_gram41_run0 :=
  box12134_5_gram41_run0_eq

def box12134_5_gram41 : Tree 12 := .close 2 0x87418731
private theorem box12134_5_gram41_checked : box12134_5_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram41_run (by decide +kernel)

def box12134_5_gram39 : Tree 12 := .split 80 0x74b981a7a194719491748793974191a7a1949783918381738741719487a397839183a87381738741719487a3849397839183a8738173874143bab394719487a397839183a8738173874143bab394719487a397839183a87381738741719487a3849397839183a8738173874143bab39487a3a8738173874187a38493a8738173874143bab39487a38493a873874143bab3948493817343bab39487a3a8938193 9 10 (135871644451701) box12134_5_gram40 box12134_5_gram41
private theorem box12134_5_gram39_checked : box12134_5_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram39_run box12134_5_gram39_left_eq box12134_5_gram39_right_eq box12134_5_gram40_checked box12134_5_gram41_checked

def box12134_5_gram35 : Tree 12 := .split 7 0x43bab39443bab39443bab394b3a7 3 9 (89116408366095) box12134_5_gram36 box12134_5_gram39
private theorem box12134_5_gram35_checked : box12134_5_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram35_run box12134_5_gram35_left_eq box12134_5_gram35_right_eq box12134_5_gram36_checked box12134_5_gram39_checked

def box12134_5_gram33 : Tree 12 := .split 2 0x97bab4a9 3 10 (-157583819254931) box12134_5_gram34 box12134_5_gram35
private theorem box12134_5_gram33_checked : box12134_5_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram33_run box12134_5_gram33_left_eq box12134_5_gram33_right_eq box12134_5_gram34_checked box12134_5_gram35_checked

private def box12134_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram32_right.bind (run row12134Orientation.signs 28 0xa873874184ba81a7a894a1838471a8508193a09381739031917487a3978397baa895b76575b487a395ba84ba54baa8b954b9b4a991a4a394))).map Grid.toRows)
private def box12134_5_gram42_run0 : Option (Grid 12) := box12134_5_gram42_run0Rows.map Grid.ofRows
private theorem box12134_5_gram42_run0_eq : (box12134_5_gram32_right.bind (run row12134Orientation.signs 28 0xa873874184ba81a7a894a1838471a8508193a09381739031917487a3978397baa895b76575b487a395ba84ba54baa8b954b9b4a991a4a394)) = box12134_5_gram42_run0 := by decide +kernel

private theorem box12134_5_gram42_run : box12134_5_gram32_right.bind (run row12134Orientation.signs 28 0xa873874184ba81a7a894a1838471a8508193a09381739031917487a3978397baa895b76575b487a395ba84ba54baa8b954b9b4a991a4a394) = box12134_5_gram42_run0 :=
  box12134_5_gram42_run0_eq

def box12134_5_gram42 : Tree 12 := .close 28 0xa873874184ba81a7a894a1838471a8508193a09381739031917487a3978397baa895b76575b487a395ba84ba54baa8b954b9b4a991a4a394
private theorem box12134_5_gram42_checked : box12134_5_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram42_run (by decide +kernel)

def box12134_5_gram32 : Tree 12 := .split 1 0xa394 9 10 (159249262494504) box12134_5_gram33 box12134_5_gram42
private theorem box12134_5_gram32_checked : box12134_5_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram32_run box12134_5_gram32_left_eq box12134_5_gram32_right_eq box12134_5_gram33_checked box12134_5_gram42_checked

def box12134_5_gram20 : Tree 12 := .split 1 0x91a4 3 9 (65738790323292) box12134_5_gram21 box12134_5_gram32
private theorem box12134_5_gram20_checked : box12134_5_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram20_run box12134_5_gram20_left_eq box12134_5_gram20_right_eq box12134_5_gram21_checked box12134_5_gram32_checked

def box12134_5_gram2 : Tree 12 := .split 2 0x43a7a173 9 10 (112494026408898) box12134_5_gram3 box12134_5_gram20
theorem box12134_5_gram2_checked : box12134_5_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram2_run box12134_5_gram2_left_eq box12134_5_gram2_right_eq box12134_5_gram3_checked box12134_5_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
