module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

/-! # Gram checks for row 12134 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173))).map Grid.toRows)
private def box12134_4_gram2_run0 : Option (Grid 12) := box12134_4_gram2_run0Rows.map Grid.ofRows
private theorem box12134_4_gram2_run0_eq : (box12134_4_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173)) = box12134_4_gram2_run0 := by decide +kernel

private theorem box12134_4_gram2_run : box12134_4_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173) = box12134_4_gram2_run0 :=
  box12134_4_gram2_run0_eq

private def box12134_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram2_run0 0 0 9 10 (111770001300543) false).map Grid.toRows)
private def box12134_4_gram2_left : Option (Grid 12) := box12134_4_gram2_leftRows.map Grid.ofRows
private theorem box12134_4_gram2_left_eq : splitChild? row12134Orientation.signs box12134_4_gram2_run0 0 0 9 10 (111770001300543) false = box12134_4_gram2_left := by decide +kernel

private def box12134_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram2_run0 0 0 9 10 (111770001300543) true).map Grid.toRows)
private def box12134_4_gram2_right : Option (Grid 12) := box12134_4_gram2_rightRows.map Grid.ofRows
private theorem box12134_4_gram2_right_eq : splitChild? row12134Orientation.signs box12134_4_gram2_run0 0 0 9 10 (111770001300543) true = box12134_4_gram2_right := by decide +kernel

private def box12134_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_4_gram3_run0 : Option (Grid 12) := box12134_4_gram3_run0Rows.map Grid.ofRows
private theorem box12134_4_gram3_run0_eq : (box12134_4_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_4_gram3_run0 := by decide +kernel

private theorem box12134_4_gram3_run : box12134_4_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_4_gram3_run0 :=
  box12134_4_gram3_run0_eq

private def box12134_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram3_run0 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram3_left : Option (Grid 12) := box12134_4_gram3_leftRows.map Grid.ofRows
private theorem box12134_4_gram3_left_eq : splitChild? row12134Orientation.signs box12134_4_gram3_run0 0 0 3 9 (64837470614226) false = box12134_4_gram3_left := by decide +kernel

private def box12134_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram3_run0 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram3_right : Option (Grid 12) := box12134_4_gram3_rightRows.map Grid.ofRows
private theorem box12134_4_gram3_right_eq : splitChild? row12134Orientation.signs box12134_4_gram3_run0 0 0 3 9 (64837470614226) true = box12134_4_gram3_right := by decide +kernel

private theorem box12134_4_gram4_run : box12134_4_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram3_left

private def box12134_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram3_left 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box12134_4_gram4_left : Option (Grid 12) := box12134_4_gram4_leftRows.map Grid.ofRows
private theorem box12134_4_gram4_left_eq : splitChild? row12134Orientation.signs box12134_4_gram3_left 0 0 3 10 (-158702531986861) false = box12134_4_gram4_left := by decide +kernel

private def box12134_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram3_left 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box12134_4_gram4_right : Option (Grid 12) := box12134_4_gram4_rightRows.map Grid.ofRows
private theorem box12134_4_gram4_right_eq : splitChild? row12134Orientation.signs box12134_4_gram3_left 0 0 3 10 (-158702531986861) true = box12134_4_gram4_right := by decide +kernel

private def box12134_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram4_left.bind (run row12134Orientation.signs 8 0xa031a19491749783914343a787a3a873))).map Grid.toRows)
private def box12134_4_gram5_run0 : Option (Grid 12) := box12134_4_gram5_run0Rows.map Grid.ofRows
private theorem box12134_4_gram5_run0_eq : (box12134_4_gram4_left.bind (run row12134Orientation.signs 8 0xa031a19491749783914343a787a3a873)) = box12134_4_gram5_run0 := by decide +kernel

private theorem box12134_4_gram5_run : box12134_4_gram4_left.bind (run row12134Orientation.signs 8 0xa031a19491749783914343a787a3a873) = box12134_4_gram5_run0 :=
  box12134_4_gram5_run0_eq

def box12134_4_gram5 : Tree 12 := .close 8 0xa031a19491749783914343a787a3a873
private theorem box12134_4_gram5_checked : box12134_4_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram5_run (by decide +kernel)

private def box12134_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_4_gram6_run0 : Option (Grid 12) := box12134_4_gram6_run0Rows.map Grid.ofRows
private theorem box12134_4_gram6_run0_eq : (box12134_4_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_4_gram6_run0 := by decide +kernel

private theorem box12134_4_gram6_run : box12134_4_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_4_gram6_run0 :=
  box12134_4_gram6_run0_eq

private def box12134_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram6_run0 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram6_left : Option (Grid 12) := box12134_4_gram6_leftRows.map Grid.ofRows
private theorem box12134_4_gram6_left_eq : splitChild? row12134Orientation.signs box12134_4_gram6_run0 0 0 9 10 (64837470614226) false = box12134_4_gram6_left := by decide +kernel

private def box12134_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram6_run0 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram6_right : Option (Grid 12) := box12134_4_gram6_rightRows.map Grid.ofRows
private theorem box12134_4_gram6_right_eq : splitChild? row12134Orientation.signs box12134_4_gram6_run0 0 0 9 10 (64837470614226) true = box12134_4_gram6_right := by decide +kernel

private def box12134_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_4_gram7_run0 : Option (Grid 12) := box12134_4_gram7_run0Rows.map Grid.ofRows
private theorem box12134_4_gram7_run0_eq : (box12134_4_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_4_gram7_run0 := by decide +kernel

private theorem box12134_4_gram7_run : box12134_4_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_4_gram7_run0 :=
  box12134_4_gram7_run0_eq

def box12134_4_gram7 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_4_gram7_checked : box12134_4_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram7_run (by decide +kernel)

private def box12134_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram6_right.bind (run row12134Orientation.signs 10 0x43b9b3a943a9b3a793a7b7949783b4a987a3a893))).map Grid.toRows)
private def box12134_4_gram8_run0 : Option (Grid 12) := box12134_4_gram8_run0Rows.map Grid.ofRows
private theorem box12134_4_gram8_run0_eq : (box12134_4_gram6_right.bind (run row12134Orientation.signs 10 0x43b9b3a943a9b3a793a7b7949783b4a987a3a893)) = box12134_4_gram8_run0 := by decide +kernel

private theorem box12134_4_gram8_run : box12134_4_gram6_right.bind (run row12134Orientation.signs 10 0x43b9b3a943a9b3a793a7b7949783b4a987a3a893) = box12134_4_gram8_run0 :=
  box12134_4_gram8_run0_eq

def box12134_4_gram8 : Tree 12 := .close 10 0x43b9b3a943a9b3a793a7b7949783b4a987a3a893
private theorem box12134_4_gram8_checked : box12134_4_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram8_run (by decide +kernel)

def box12134_4_gram6 : Tree 12 := .split 2 0x978387a3 9 10 (64837470614226) box12134_4_gram7 box12134_4_gram8
private theorem box12134_4_gram6_checked : box12134_4_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram6_run box12134_4_gram6_left_eq box12134_4_gram6_right_eq box12134_4_gram7_checked box12134_4_gram8_checked

def box12134_4_gram4 : Tree 12 := .split 0 0x0 3 10 (-158702531986861) box12134_4_gram5 box12134_4_gram6
private theorem box12134_4_gram4_checked : box12134_4_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram4_run box12134_4_gram4_left_eq box12134_4_gram4_right_eq box12134_4_gram5_checked box12134_4_gram6_checked

private theorem box12134_4_gram9_run : box12134_4_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram3_right

private def box12134_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram3_right 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box12134_4_gram9_left : Option (Grid 12) := box12134_4_gram9_leftRows.map Grid.ofRows
private theorem box12134_4_gram9_left_eq : splitChild? row12134Orientation.signs box12134_4_gram3_right 0 0 3 10 (-158702531986861) false = box12134_4_gram9_left := by decide +kernel

private def box12134_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram3_right 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box12134_4_gram9_right : Option (Grid 12) := box12134_4_gram9_rightRows.map Grid.ofRows
private theorem box12134_4_gram9_right_eq : splitChild? row12134Orientation.signs box12134_4_gram3_right 0 0 3 10 (-158702531986861) true = box12134_4_gram9_right := by decide +kernel

private def box12134_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram9_left.bind (run row12134Orientation.signs 12 0x974191a77194a97497838743849343a791a487a3a873a173))).map Grid.toRows)
private def box12134_4_gram10_run0 : Option (Grid 12) := box12134_4_gram10_run0Rows.map Grid.ofRows
private theorem box12134_4_gram10_run0_eq : (box12134_4_gram9_left.bind (run row12134Orientation.signs 12 0x974191a77194a97497838743849343a791a487a3a873a173)) = box12134_4_gram10_run0 := by decide +kernel

private theorem box12134_4_gram10_run : box12134_4_gram9_left.bind (run row12134Orientation.signs 12 0x974191a77194a97497838743849343a791a487a3a873a173) = box12134_4_gram10_run0 :=
  box12134_4_gram10_run0_eq

def box12134_4_gram10 : Tree 12 := .close 12 0x974191a77194a97497838743849343a791a487a3a873a173
private theorem box12134_4_gram10_checked : box12134_4_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram10_run (by decide +kernel)

private def box12134_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_4_gram11_run0 : Option (Grid 12) := box12134_4_gram11_run0Rows.map Grid.ofRows
private theorem box12134_4_gram11_run0_eq : (box12134_4_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_4_gram11_run0 := by decide +kernel

private theorem box12134_4_gram11_run : box12134_4_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_4_gram11_run0 :=
  box12134_4_gram11_run0_eq

private def box12134_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram11_run0 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram11_left : Option (Grid 12) := box12134_4_gram11_leftRows.map Grid.ofRows
private theorem box12134_4_gram11_left_eq : splitChild? row12134Orientation.signs box12134_4_gram11_run0 0 0 9 10 (64837470614226) false = box12134_4_gram11_left := by decide +kernel

private def box12134_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram11_run0 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram11_right : Option (Grid 12) := box12134_4_gram11_rightRows.map Grid.ofRows
private theorem box12134_4_gram11_right_eq : splitChild? row12134Orientation.signs box12134_4_gram11_run0 0 0 9 10 (64837470614226) true = box12134_4_gram11_right := by decide +kernel

private def box12134_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram11_left.bind (run row12134Orientation.signs 4 0x97a393a7a39797a4))).map Grid.toRows)
private def box12134_4_gram12_run0 : Option (Grid 12) := box12134_4_gram12_run0Rows.map Grid.ofRows
private theorem box12134_4_gram12_run0_eq : (box12134_4_gram11_left.bind (run row12134Orientation.signs 4 0x97a393a7a39797a4)) = box12134_4_gram12_run0 := by decide +kernel

private theorem box12134_4_gram12_run : box12134_4_gram11_left.bind (run row12134Orientation.signs 4 0x97a393a7a39797a4) = box12134_4_gram12_run0 :=
  box12134_4_gram12_run0_eq

def box12134_4_gram12 : Tree 12 := .close 4 0x97a393a7a39797a4
private theorem box12134_4_gram12_checked : box12134_4_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram12_run (by decide +kernel)

private def box12134_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_4_gram13_run0 : Option (Grid 12) := box12134_4_gram13_run0Rows.map Grid.ofRows
private theorem box12134_4_gram13_run0_eq : (box12134_4_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_4_gram13_run0 := by decide +kernel

private theorem box12134_4_gram13_run : box12134_4_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_4_gram13_run0 :=
  box12134_4_gram13_run0_eq

private def box12134_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram13_run0 0 0 3 9 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram13_left : Option (Grid 12) := box12134_4_gram13_leftRows.map Grid.ofRows
private theorem box12134_4_gram13_left_eq : splitChild? row12134Orientation.signs box12134_4_gram13_run0 0 0 3 9 (88303735957384) false = box12134_4_gram13_left := by decide +kernel

private def box12134_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram13_run0 0 0 3 9 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram13_right : Option (Grid 12) := box12134_4_gram13_rightRows.map Grid.ofRows
private theorem box12134_4_gram13_right_eq : splitChild? row12134Orientation.signs box12134_4_gram13_run0 0 0 3 9 (88303735957384) true = box12134_4_gram13_right := by decide +kernel

private def box12134_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram13_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_4_gram14_run0 : Option (Grid 12) := box12134_4_gram14_run0Rows.map Grid.ofRows
private theorem box12134_4_gram14_run0_eq : (box12134_4_gram13_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_4_gram14_run0 := by decide +kernel

private theorem box12134_4_gram14_run : box12134_4_gram13_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_4_gram14_run0 :=
  box12134_4_gram14_run0_eq

def box12134_4_gram14 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_4_gram14_checked : box12134_4_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram14_run (by decide +kernel)

private def box12134_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram13_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893))).map Grid.toRows)
private def box12134_4_gram15_run0 : Option (Grid 12) := box12134_4_gram15_run0Rows.map Grid.ofRows
private theorem box12134_4_gram15_run0_eq : (box12134_4_gram13_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893)) = box12134_4_gram15_run0 := by decide +kernel

private theorem box12134_4_gram15_run : box12134_4_gram13_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893) = box12134_4_gram15_run0 :=
  box12134_4_gram15_run0_eq

private def box12134_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram15_run0 0 0 3 10 (-135236266643703) false).map Grid.toRows)
private def box12134_4_gram15_left : Option (Grid 12) := box12134_4_gram15_leftRows.map Grid.ofRows
private theorem box12134_4_gram15_left_eq : splitChild? row12134Orientation.signs box12134_4_gram15_run0 0 0 3 10 (-135236266643703) false = box12134_4_gram15_left := by decide +kernel

private def box12134_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram15_run0 0 0 3 10 (-135236266643703) true).map Grid.toRows)
private def box12134_4_gram15_right : Option (Grid 12) := box12134_4_gram15_rightRows.map Grid.ofRows
private theorem box12134_4_gram15_right_eq : splitChild? row12134Orientation.signs box12134_4_gram15_run0 0 0 3 10 (-135236266643703) true = box12134_4_gram15_right := by decide +kernel

private def box12134_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram15_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_4_gram16_run0 : Option (Grid 12) := box12134_4_gram16_run0Rows.map Grid.ofRows
private theorem box12134_4_gram16_run0_eq : (box12134_4_gram15_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893)) = box12134_4_gram16_run0 := by decide +kernel

private theorem box12134_4_gram16_run : box12134_4_gram15_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893) = box12134_4_gram16_run0 :=
  box12134_4_gram16_run0_eq

def box12134_4_gram16 : Tree 12 := .close 7 0x917497a397839183817387a3a893
private theorem box12134_4_gram16_checked : box12134_4_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram16_run (by decide +kernel)

private def box12134_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram15_right.bind (run row12134Orientation.signs 12 0x31bab1a9b3a7a197b794b194917497a3978391a487a3a893))).map Grid.toRows)
private def box12134_4_gram17_run0 : Option (Grid 12) := box12134_4_gram17_run0Rows.map Grid.ofRows
private theorem box12134_4_gram17_run0_eq : (box12134_4_gram15_right.bind (run row12134Orientation.signs 12 0x31bab1a9b3a7a197b794b194917497a3978391a487a3a893)) = box12134_4_gram17_run0 := by decide +kernel

private theorem box12134_4_gram17_run : box12134_4_gram15_right.bind (run row12134Orientation.signs 12 0x31bab1a9b3a7a197b794b194917497a3978391a487a3a893) = box12134_4_gram17_run0 :=
  box12134_4_gram17_run0_eq

def box12134_4_gram17 : Tree 12 := .close 12 0x31bab1a9b3a7a197b794b194917497a3978391a487a3a893
private theorem box12134_4_gram17_checked : box12134_4_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram17_run (by decide +kernel)

def box12134_4_gram15 : Tree 12 := .split 5 0x97bab794978387a3a893 3 10 (-135236266643703) box12134_4_gram16 box12134_4_gram17
private theorem box12134_4_gram15_checked : box12134_4_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram15_run box12134_4_gram15_left_eq box12134_4_gram15_right_eq box12134_4_gram16_checked box12134_4_gram17_checked

def box12134_4_gram13 : Tree 12 := .split 1 0xb4a9 3 9 (88303735957384) box12134_4_gram14 box12134_4_gram15
private theorem box12134_4_gram13_checked : box12134_4_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram13_run box12134_4_gram13_left_eq box12134_4_gram13_right_eq box12134_4_gram14_checked box12134_4_gram15_checked

def box12134_4_gram11 : Tree 12 := .split 2 0x978387a3 9 10 (64837470614226) box12134_4_gram12 box12134_4_gram13
private theorem box12134_4_gram11_checked : box12134_4_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram11_run box12134_4_gram11_left_eq box12134_4_gram11_right_eq box12134_4_gram12_checked box12134_4_gram13_checked

def box12134_4_gram9 : Tree 12 := .split 0 0x0 3 10 (-158702531986861) box12134_4_gram10 box12134_4_gram11
private theorem box12134_4_gram9_checked : box12134_4_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram9_run box12134_4_gram9_left_eq box12134_4_gram9_right_eq box12134_4_gram10_checked box12134_4_gram11_checked

def box12134_4_gram3 : Tree 12 := .split 1 0x97a4 3 9 (64837470614226) box12134_4_gram4 box12134_4_gram9
private theorem box12134_4_gram3_checked : box12134_4_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram3_run box12134_4_gram3_left_eq box12134_4_gram3_right_eq box12134_4_gram4_checked box12134_4_gram9_checked

private def box12134_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_4_gram18_run0 : Option (Grid 12) := box12134_4_gram18_run0Rows.map Grid.ofRows
private theorem box12134_4_gram18_run0_eq : (box12134_4_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_4_gram18_run0 := by decide +kernel

private theorem box12134_4_gram18_run : box12134_4_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_4_gram18_run0 :=
  box12134_4_gram18_run0_eq

private def box12134_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram18_run0 0 0 9 10 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram18_left : Option (Grid 12) := box12134_4_gram18_leftRows.map Grid.ofRows
private theorem box12134_4_gram18_left_eq : splitChild? row12134Orientation.signs box12134_4_gram18_run0 0 0 9 10 (158702531986860) false = box12134_4_gram18_left := by decide +kernel

private def box12134_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram18_run0 0 0 9 10 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram18_right : Option (Grid 12) := box12134_4_gram18_rightRows.map Grid.ofRows
private theorem box12134_4_gram18_right_eq : splitChild? row12134Orientation.signs box12134_4_gram18_run0 0 0 9 10 (158702531986860) true = box12134_4_gram18_right := by decide +kernel

private def box12134_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram18_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_4_gram19_run0 : Option (Grid 12) := box12134_4_gram19_run0Rows.map Grid.ofRows
private theorem box12134_4_gram19_run0_eq : (box12134_4_gram18_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_4_gram19_run0 := by decide +kernel

private theorem box12134_4_gram19_run : box12134_4_gram18_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_4_gram19_run0 :=
  box12134_4_gram19_run0_eq

private def box12134_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram19_run0 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram19_left : Option (Grid 12) := box12134_4_gram19_leftRows.map Grid.ofRows
private theorem box12134_4_gram19_left_eq : splitChild? row12134Orientation.signs box12134_4_gram19_run0 0 0 3 9 (64837470614226) false = box12134_4_gram19_left := by decide +kernel

private def box12134_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram19_run0 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram19_right : Option (Grid 12) := box12134_4_gram19_rightRows.map Grid.ofRows
private theorem box12134_4_gram19_right_eq : splitChild? row12134Orientation.signs box12134_4_gram19_run0 0 0 3 9 (64837470614226) true = box12134_4_gram19_right := by decide +kernel

private def box12134_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram19_left.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_4_gram20_run0 : Option (Grid 12) := box12134_4_gram20_run0Rows.map Grid.ofRows
private theorem box12134_4_gram20_run0_eq : (box12134_4_gram19_left.bind (run row12134Orientation.signs 1 0xa394)) = box12134_4_gram20_run0 := by decide +kernel

private theorem box12134_4_gram20_run : box12134_4_gram19_left.bind (run row12134Orientation.signs 1 0xa394) = box12134_4_gram20_run0 :=
  box12134_4_gram20_run0_eq

private def box12134_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram20_run0 0 0 3 10 (-153442197840837) false).map Grid.toRows)
private def box12134_4_gram20_left : Option (Grid 12) := box12134_4_gram20_leftRows.map Grid.ofRows
private theorem box12134_4_gram20_left_eq : splitChild? row12134Orientation.signs box12134_4_gram20_run0 0 0 3 10 (-153442197840837) false = box12134_4_gram20_left := by decide +kernel

private def box12134_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram20_run0 0 0 3 10 (-153442197840837) true).map Grid.toRows)
private def box12134_4_gram20_right : Option (Grid 12) := box12134_4_gram20_rightRows.map Grid.ofRows
private theorem box12134_4_gram20_right_eq : splitChild? row12134Orientation.signs box12134_4_gram20_run0 0 0 3 10 (-153442197840837) true = box12134_4_gram20_right := by decide +kernel

private def box12134_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram20_left.bind (run row12134Orientation.signs 5 0x978387a3a893a873a173))).map Grid.toRows)
private def box12134_4_gram21_run0 : Option (Grid 12) := box12134_4_gram21_run0Rows.map Grid.ofRows
private theorem box12134_4_gram21_run0_eq : (box12134_4_gram20_left.bind (run row12134Orientation.signs 5 0x978387a3a893a873a173)) = box12134_4_gram21_run0 := by decide +kernel

private theorem box12134_4_gram21_run : box12134_4_gram20_left.bind (run row12134Orientation.signs 5 0x978387a3a893a873a173) = box12134_4_gram21_run0 :=
  box12134_4_gram21_run0_eq

private def box12134_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram21_run0 0 0 9 10 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram21_left : Option (Grid 12) := box12134_4_gram21_leftRows.map Grid.ofRows
private theorem box12134_4_gram21_left_eq : splitChild? row12134Orientation.signs box12134_4_gram21_run0 0 0 9 10 (135236266643701) false = box12134_4_gram21_left := by decide +kernel

private def box12134_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram21_run0 0 0 9 10 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram21_right : Option (Grid 12) := box12134_4_gram21_rightRows.map Grid.ofRows
private theorem box12134_4_gram21_right_eq : splitChild? row12134Orientation.signs box12134_4_gram21_run0 0 0 9 10 (135236266643701) true = box12134_4_gram21_right := by decide +kernel

private def box12134_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram21_left.bind (run row12134Orientation.signs 3 0x917497ba91a7))).map Grid.toRows)
private def box12134_4_gram22_run0 : Option (Grid 12) := box12134_4_gram22_run0Rows.map Grid.ofRows
private theorem box12134_4_gram22_run0_eq : (box12134_4_gram21_left.bind (run row12134Orientation.signs 3 0x917497ba91a7)) = box12134_4_gram22_run0 := by decide +kernel

private theorem box12134_4_gram22_run : box12134_4_gram21_left.bind (run row12134Orientation.signs 3 0x917497ba91a7) = box12134_4_gram22_run0 :=
  box12134_4_gram22_run0_eq

def box12134_4_gram22 : Tree 12 := .close 3 0x917497ba91a7
private theorem box12134_4_gram22_checked : box12134_4_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram22_run (by decide +kernel)

private def box12134_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram21_right.bind (run row12134Orientation.signs 8 0x91a79174974343bab4a9b3a791a4a394))).map Grid.toRows)
private def box12134_4_gram23_run0 : Option (Grid 12) := box12134_4_gram23_run0Rows.map Grid.ofRows
private theorem box12134_4_gram23_run0_eq : (box12134_4_gram21_right.bind (run row12134Orientation.signs 8 0x91a79174974343bab4a9b3a791a4a394)) = box12134_4_gram23_run0 := by decide +kernel

private theorem box12134_4_gram23_run : box12134_4_gram21_right.bind (run row12134Orientation.signs 8 0x91a79174974343bab4a9b3a791a4a394) = box12134_4_gram23_run0 :=
  box12134_4_gram23_run0_eq

def box12134_4_gram23 : Tree 12 := .close 8 0x91a79174974343bab4a9b3a791a4a394
private theorem box12134_4_gram23_checked : box12134_4_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram23_run (by decide +kernel)

def box12134_4_gram21 : Tree 12 := .split 5 0x978387a3a893a873a173 9 10 (135236266643701) box12134_4_gram22 box12134_4_gram23
private theorem box12134_4_gram21_checked : box12134_4_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram21_run box12134_4_gram21_left_eq box12134_4_gram21_right_eq box12134_4_gram22_checked box12134_4_gram23_checked

private def box12134_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram20_right.bind (run row12134Orientation.signs 5 0xa0737083b3a787a3a893))).map Grid.toRows)
private def box12134_4_gram24_run0 : Option (Grid 12) := box12134_4_gram24_run0Rows.map Grid.ofRows
private theorem box12134_4_gram24_run0_eq : (box12134_4_gram20_right.bind (run row12134Orientation.signs 5 0xa0737083b3a787a3a893)) = box12134_4_gram24_run0 := by decide +kernel

private theorem box12134_4_gram24_run : box12134_4_gram20_right.bind (run row12134Orientation.signs 5 0xa0737083b3a787a3a893) = box12134_4_gram24_run0 :=
  box12134_4_gram24_run0_eq

private def box12134_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram24_run0 0 0 9 10 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram24_left : Option (Grid 12) := box12134_4_gram24_leftRows.map Grid.ofRows
private theorem box12134_4_gram24_left_eq : splitChild? row12134Orientation.signs box12134_4_gram24_run0 0 0 9 10 (135236266643701) false = box12134_4_gram24_left := by decide +kernel

private def box12134_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram24_run0 0 0 9 10 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram24_right : Option (Grid 12) := box12134_4_gram24_rightRows.map Grid.ofRows
private theorem box12134_4_gram24_right_eq : splitChild? row12134Orientation.signs box12134_4_gram24_run0 0 0 9 10 (135236266643701) true = box12134_4_gram24_right := by decide +kernel

private def box12134_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram24_left.bind (run row12134Orientation.signs 6 0xa043403143ba43b9b4a9b394))).map Grid.toRows)
private def box12134_4_gram25_run0 : Option (Grid 12) := box12134_4_gram25_run0Rows.map Grid.ofRows
private theorem box12134_4_gram25_run0_eq : (box12134_4_gram24_left.bind (run row12134Orientation.signs 6 0xa043403143ba43b9b4a9b394)) = box12134_4_gram25_run0 := by decide +kernel

private theorem box12134_4_gram25_run : box12134_4_gram24_left.bind (run row12134Orientation.signs 6 0xa043403143ba43b9b4a9b394) = box12134_4_gram25_run0 :=
  box12134_4_gram25_run0_eq

def box12134_4_gram25 : Tree 12 := .close 6 0xa043403143ba43b9b4a9b394
private theorem box12134_4_gram25_checked : box12134_4_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram25_run (by decide +kernel)

private def box12134_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram24_right.bind (run row12134Orientation.signs 8 0xb3a9b3a7b794b394978397ba43bab4a9))).map Grid.toRows)
private def box12134_4_gram26_run0 : Option (Grid 12) := box12134_4_gram26_run0Rows.map Grid.ofRows
private theorem box12134_4_gram26_run0_eq : (box12134_4_gram24_right.bind (run row12134Orientation.signs 8 0xb3a9b3a7b794b394978397ba43bab4a9)) = box12134_4_gram26_run0 := by decide +kernel

private theorem box12134_4_gram26_run : box12134_4_gram24_right.bind (run row12134Orientation.signs 8 0xb3a9b3a7b794b394978397ba43bab4a9) = box12134_4_gram26_run0 :=
  box12134_4_gram26_run0_eq

def box12134_4_gram26 : Tree 12 := .close 8 0xb3a9b3a7b794b394978397ba43bab4a9
private theorem box12134_4_gram26_checked : box12134_4_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram26_run (by decide +kernel)

def box12134_4_gram24 : Tree 12 := .split 5 0xa0737083b3a787a3a893 9 10 (135236266643701) box12134_4_gram25 box12134_4_gram26
private theorem box12134_4_gram24_checked : box12134_4_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram24_run box12134_4_gram24_left_eq box12134_4_gram24_right_eq box12134_4_gram25_checked box12134_4_gram26_checked

def box12134_4_gram20 : Tree 12 := .split 1 0xa394 3 10 (-153442197840837) box12134_4_gram21 box12134_4_gram24
private theorem box12134_4_gram20_checked : box12134_4_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram20_run box12134_4_gram20_left_eq box12134_4_gram20_right_eq box12134_4_gram21_checked box12134_4_gram24_checked

private theorem box12134_4_gram27_run : box12134_4_gram19_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram19_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram19_right

private def box12134_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram19_right 0 0 3 10 (-157914095240392) false).map Grid.toRows)
private def box12134_4_gram27_left : Option (Grid 12) := box12134_4_gram27_leftRows.map Grid.ofRows
private theorem box12134_4_gram27_left_eq : splitChild? row12134Orientation.signs box12134_4_gram19_right 0 0 3 10 (-157914095240392) false = box12134_4_gram27_left := by decide +kernel

private def box12134_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram19_right 0 0 3 10 (-157914095240392) true).map Grid.toRows)
private def box12134_4_gram27_right : Option (Grid 12) := box12134_4_gram27_rightRows.map Grid.ofRows
private theorem box12134_4_gram27_right_eq : splitChild? row12134Orientation.signs box12134_4_gram19_right 0 0 3 10 (-157914095240392) true = box12134_4_gram27_right := by decide +kernel

private def box12134_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram27_left.bind (run row12134Orientation.signs 12 0x3074704340314310407370848493403143a787a3a893a873))).map Grid.toRows)
private def box12134_4_gram28_run0 : Option (Grid 12) := box12134_4_gram28_run0Rows.map Grid.ofRows
private theorem box12134_4_gram28_run0_eq : (box12134_4_gram27_left.bind (run row12134Orientation.signs 12 0x3074704340314310407370848493403143a787a3a893a873)) = box12134_4_gram28_run0 := by decide +kernel

private theorem box12134_4_gram28_run : box12134_4_gram27_left.bind (run row12134Orientation.signs 12 0x3074704340314310407370848493403143a787a3a893a873) = box12134_4_gram28_run0 :=
  box12134_4_gram28_run0_eq

def box12134_4_gram28 : Tree 12 := .close 12 0x3074704340314310407370848493403143a787a3a893a873
private theorem box12134_4_gram28_checked : box12134_4_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram28_run (by decide +kernel)

private def box12134_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram27_right.bind (run row12134Orientation.signs 3 0x43bab394b3a7))).map Grid.toRows)
private def box12134_4_gram29_run0 : Option (Grid 12) := box12134_4_gram29_run0Rows.map Grid.ofRows
private theorem box12134_4_gram29_run0_eq : (box12134_4_gram27_right.bind (run row12134Orientation.signs 3 0x43bab394b3a7)) = box12134_4_gram29_run0 := by decide +kernel

private theorem box12134_4_gram29_run : box12134_4_gram27_right.bind (run row12134Orientation.signs 3 0x43bab394b3a7) = box12134_4_gram29_run0 :=
  box12134_4_gram29_run0_eq

private def box12134_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram29_run0 0 0 3 9 (88303735957384) false).map Grid.toRows)
private def box12134_4_gram29_left : Option (Grid 12) := box12134_4_gram29_leftRows.map Grid.ofRows
private theorem box12134_4_gram29_left_eq : splitChild? row12134Orientation.signs box12134_4_gram29_run0 0 0 3 9 (88303735957384) false = box12134_4_gram29_left := by decide +kernel

private def box12134_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram29_run0 0 0 3 9 (88303735957384) true).map Grid.toRows)
private def box12134_4_gram29_right : Option (Grid 12) := box12134_4_gram29_rightRows.map Grid.ofRows
private theorem box12134_4_gram29_right_eq : splitChild? row12134Orientation.signs box12134_4_gram29_run0 0 0 3 9 (88303735957384) true = box12134_4_gram29_right := by decide +kernel

private def box12134_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram29_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_4_gram30_run0 : Option (Grid 12) := box12134_4_gram30_run0Rows.map Grid.ofRows
private theorem box12134_4_gram30_run0_eq : (box12134_4_gram29_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_4_gram30_run0 := by decide +kernel

private theorem box12134_4_gram30_run : box12134_4_gram29_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_4_gram30_run0 :=
  box12134_4_gram30_run0_eq

private def box12134_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram30_run0 0 0 9 10 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram30_left : Option (Grid 12) := box12134_4_gram30_leftRows.map Grid.ofRows
private theorem box12134_4_gram30_left_eq : splitChild? row12134Orientation.signs box12134_4_gram30_run0 0 0 9 10 (135236266643701) false = box12134_4_gram30_left := by decide +kernel

private def box12134_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram30_run0 0 0 9 10 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram30_right : Option (Grid 12) := box12134_4_gram30_rightRows.map Grid.ofRows
private theorem box12134_4_gram30_right_eq : splitChild? row12134Orientation.signs box12134_4_gram30_run0 0 0 9 10 (135236266643701) true = box12134_4_gram30_right := by decide +kernel

private def box12134_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram30_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9))).map Grid.toRows)
private def box12134_4_gram31_run0 : Option (Grid 12) := box12134_4_gram31_run0Rows.map Grid.ofRows
private theorem box12134_4_gram31_run0_eq : (box12134_4_gram30_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9)) = box12134_4_gram31_run0 := by decide +kernel

private theorem box12134_4_gram31_run : box12134_4_gram30_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9) = box12134_4_gram31_run0 :=
  box12134_4_gram31_run0_eq

def box12134_4_gram31 : Tree 12 := .close 6 0xb3a9b3a7b794b39443bab4a9
private theorem box12134_4_gram31_checked : box12134_4_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram31_run (by decide +kernel)

private def box12134_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram30_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794978397bab4a987a3a893))).map Grid.toRows)
private def box12134_4_gram32_run0 : Option (Grid 12) := box12134_4_gram32_run0Rows.map Grid.ofRows
private theorem box12134_4_gram32_run0_eq : (box12134_4_gram30_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794978397bab4a987a3a893)) = box12134_4_gram32_run0 := by decide +kernel

private theorem box12134_4_gram32_run : box12134_4_gram30_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794978397bab4a987a3a893) = box12134_4_gram32_run0 :=
  box12134_4_gram32_run0_eq

def box12134_4_gram32 : Tree 12 := .close 8 0x43b9b3a7b794978397bab4a987a3a893
private theorem box12134_4_gram32_checked : box12134_4_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram32_run (by decide +kernel)

def box12134_4_gram30 : Tree 12 := .split 3 0x978387a3a893 9 10 (135236266643701) box12134_4_gram31 box12134_4_gram32
private theorem box12134_4_gram30_checked : box12134_4_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram30_run box12134_4_gram30_left_eq box12134_4_gram30_right_eq box12134_4_gram31_checked box12134_4_gram32_checked

private def box12134_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram29_right.bind (run row12134Orientation.signs 32 0x8741873174b981a7a194719491748793974191a7a1949783918381738741719487a397839183a8738173874187a3a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193))).map Grid.toRows)
private def box12134_4_gram33_run0 : Option (Grid 12) := box12134_4_gram33_run0Rows.map Grid.ofRows
private theorem box12134_4_gram33_run0_eq : (box12134_4_gram29_right.bind (run row12134Orientation.signs 32 0x8741873174b981a7a194719491748793974191a7a1949783918381738741719487a397839183a8738173874187a3a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193)) = box12134_4_gram33_run0 := by decide +kernel

private def box12134_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram33_run0.bind (run row12134Orientation.signs 11 0x8741873174b981a7a194719491748793974191a7a194))).map Grid.toRows)
private def box12134_4_gram33_run32 : Option (Grid 12) := box12134_4_gram33_run32Rows.map Grid.ofRows
private theorem box12134_4_gram33_run32_eq : (box12134_4_gram33_run0.bind (run row12134Orientation.signs 11 0x8741873174b981a7a194719491748793974191a7a194)) = box12134_4_gram33_run32 := by decide +kernel

private theorem box12134_4_gram33_run : box12134_4_gram29_right.bind (run row12134Orientation.signs 43 0x8741873174b981a7a194719491748793974191a7a1949783918381738741719487a397839183a8738173874187a3a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193) = box12134_4_gram33_run32 :=
  run_from_eq row12134Orientation.signs 32 11 0x8741873174b981a7a194719491748793974191a7a1949783918381738741719487a397839183a8738173874187a3a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193 box12134_4_gram33_run0_eq (box12134_4_gram33_run32_eq)

def box12134_4_gram33 : Tree 12 := .close 43 0x8741873174b981a7a194719491748793974191a7a1949783918381738741719487a397839183a8738173874187a3a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193
private theorem box12134_4_gram33_checked : box12134_4_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram33_run (by decide +kernel)

def box12134_4_gram29 : Tree 12 := .split 3 0x43bab394b3a7 3 9 (88303735957384) box12134_4_gram30 box12134_4_gram33
private theorem box12134_4_gram29_checked : box12134_4_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram29_run box12134_4_gram29_left_eq box12134_4_gram29_right_eq box12134_4_gram30_checked box12134_4_gram33_checked

def box12134_4_gram27 : Tree 12 := .split 0 0x0 3 10 (-157914095240392) box12134_4_gram28 box12134_4_gram29
private theorem box12134_4_gram27_checked : box12134_4_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram27_run box12134_4_gram27_left_eq box12134_4_gram27_right_eq box12134_4_gram28_checked box12134_4_gram29_checked

def box12134_4_gram19 : Tree 12 := .split 2 0x97bab4a9 3 9 (64837470614226) box12134_4_gram20 box12134_4_gram27
private theorem box12134_4_gram19_checked : box12134_4_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram19_run box12134_4_gram19_left_eq box12134_4_gram19_right_eq box12134_4_gram20_checked box12134_4_gram27_checked

private def box12134_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram18_right.bind (run row12134Orientation.signs 14 0x9174817397bab76575b487a397a5a895b49595ba54ba54b9b4a991a4))).map Grid.toRows)
private def box12134_4_gram34_run0 : Option (Grid 12) := box12134_4_gram34_run0Rows.map Grid.ofRows
private theorem box12134_4_gram34_run0_eq : (box12134_4_gram18_right.bind (run row12134Orientation.signs 14 0x9174817397bab76575b487a397a5a895b49595ba54ba54b9b4a991a4)) = box12134_4_gram34_run0 := by decide +kernel

private theorem box12134_4_gram34_run : box12134_4_gram18_right.bind (run row12134Orientation.signs 14 0x9174817397bab76575b487a397a5a895b49595ba54ba54b9b4a991a4) = box12134_4_gram34_run0 :=
  box12134_4_gram34_run0_eq

private def box12134_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram34_run0 0 0 3 9 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram34_left : Option (Grid 12) := box12134_4_gram34_leftRows.map Grid.ofRows
private theorem box12134_4_gram34_left_eq : splitChild? row12134Orientation.signs box12134_4_gram34_run0 0 0 3 9 (64837470614226) false = box12134_4_gram34_left := by decide +kernel

private def box12134_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram34_run0 0 0 3 9 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram34_right : Option (Grid 12) := box12134_4_gram34_rightRows.map Grid.ofRows
private theorem box12134_4_gram34_right_eq : splitChild? row12134Orientation.signs box12134_4_gram34_run0 0 0 3 9 (64837470614226) true = box12134_4_gram34_right := by decide +kernel

private def box12134_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram34_left.bind (run row12134Orientation.signs 32 0x54b9a895b495903195809174903197ba9174b75497ba54b997a5b495b754958054b9903195809174903197ba97a5b495b76575b49174958054b997a5b495903195809174903197bab76575b4917454b997a5958053989031))).map Grid.toRows)
private def box12134_4_gram35_run0 : Option (Grid 12) := box12134_4_gram35_run0Rows.map Grid.ofRows
private theorem box12134_4_gram35_run0_eq : (box12134_4_gram34_left.bind (run row12134Orientation.signs 32 0x54b9a895b495903195809174903197ba9174b75497ba54b997a5b495b754958054b9903195809174903197ba97a5b495b76575b49174958054b997a5b495903195809174903197bab76575b4917454b997a5958053989031)) = box12134_4_gram35_run0 := by decide +kernel

private def box12134_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram35_run0.bind (run row12134Orientation.signs 12 0x54b9a895b495903195809174903197ba9174b75497ba54b9))).map Grid.toRows)
private def box12134_4_gram35_run32 : Option (Grid 12) := box12134_4_gram35_run32Rows.map Grid.ofRows
private theorem box12134_4_gram35_run32_eq : (box12134_4_gram35_run0.bind (run row12134Orientation.signs 12 0x54b9a895b495903195809174903197ba9174b75497ba54b9)) = box12134_4_gram35_run32 := by decide +kernel

private theorem box12134_4_gram35_run : box12134_4_gram34_left.bind (run row12134Orientation.signs 44 0x54b9a895b495903195809174903197ba9174b75497ba54b997a5b495b754958054b9903195809174903197ba97a5b495b76575b49174958054b997a5b495903195809174903197bab76575b4917454b997a5958053989031) = box12134_4_gram35_run32 :=
  run_from_eq row12134Orientation.signs 32 12 0x54b9a895b495903195809174903197ba9174b75497ba54b997a5b495b754958054b9903195809174903197ba97a5b495b76575b49174958054b997a5b495903195809174903197bab76575b4917454b997a5958053989031 box12134_4_gram35_run0_eq (box12134_4_gram35_run32_eq)

private def box12134_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram35_run32 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box12134_4_gram35_left : Option (Grid 12) := box12134_4_gram35_leftRows.map Grid.ofRows
private theorem box12134_4_gram35_left_eq : splitChild? row12134Orientation.signs box12134_4_gram35_run32 0 0 3 10 (-158702531986861) false = box12134_4_gram35_left := by decide +kernel

private def box12134_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram35_run32 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box12134_4_gram35_right : Option (Grid 12) := box12134_4_gram35_rightRows.map Grid.ofRows
private theorem box12134_4_gram35_right_eq : splitChild? row12134Orientation.signs box12134_4_gram35_run32 0 0 3 10 (-158702531986861) true = box12134_4_gram35_right := by decide +kernel

private def box12134_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram35_left.bind (run row12134Orientation.signs 2 0xa098a873))).map Grid.toRows)
private def box12134_4_gram36_run0 : Option (Grid 12) := box12134_4_gram36_run0Rows.map Grid.ofRows
private theorem box12134_4_gram36_run0_eq : (box12134_4_gram35_left.bind (run row12134Orientation.signs 2 0xa098a873)) = box12134_4_gram36_run0 := by decide +kernel

private theorem box12134_4_gram36_run : box12134_4_gram35_left.bind (run row12134Orientation.signs 2 0xa098a873) = box12134_4_gram36_run0 :=
  box12134_4_gram36_run0_eq

def box12134_4_gram36 : Tree 12 := .close 2 0xa098a873
private theorem box12134_4_gram36_checked : box12134_4_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram36_run (by decide +kernel)

private def box12134_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram35_right.bind (run row12134Orientation.signs 23 0x937474939743439197ba43bab3a79174b75475a3b493978397ba43ba54b953b9b398b3a7b895b75487a375a39580))).map Grid.toRows)
private def box12134_4_gram37_run0 : Option (Grid 12) := box12134_4_gram37_run0Rows.map Grid.ofRows
private theorem box12134_4_gram37_run0_eq : (box12134_4_gram35_right.bind (run row12134Orientation.signs 23 0x937474939743439197ba43bab3a79174b75475a3b493978397ba43ba54b953b9b398b3a7b895b75487a375a39580)) = box12134_4_gram37_run0 := by decide +kernel

private theorem box12134_4_gram37_run : box12134_4_gram35_right.bind (run row12134Orientation.signs 23 0x937474939743439197ba43bab3a79174b75475a3b493978397ba43ba54b953b9b398b3a7b895b75487a375a39580) = box12134_4_gram37_run0 :=
  box12134_4_gram37_run0_eq

def box12134_4_gram37 : Tree 12 := .close 23 0x937474939743439197ba43bab3a79174b75475a3b493978397ba43ba54b953b9b398b3a7b895b75487a375a39580
private theorem box12134_4_gram37_checked : box12134_4_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram37_run (by decide +kernel)

def box12134_4_gram35 : Tree 12 := .split 44 0x54b9a895b495903195809174903197ba9174b75497ba54b997a5b495b754958054b9903195809174903197ba97a5b495b76575b49174958054b997a5b495903195809174903197bab76575b4917454b997a5958053989031 3 10 (-158702531986861) box12134_4_gram36 box12134_4_gram37
private theorem box12134_4_gram35_checked : box12134_4_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram35_run box12134_4_gram35_left_eq box12134_4_gram35_right_eq box12134_4_gram36_checked box12134_4_gram37_checked

private def box12134_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram34_right.bind (run row12134Orientation.signs 28 0x87a1a871874181a7a187a89487a38193a183a3918471a187a894917487a381739781847184baa89587a39580a8505098a3948193a0939031))).map Grid.toRows)
private def box12134_4_gram38_run0 : Option (Grid 12) := box12134_4_gram38_run0Rows.map Grid.ofRows
private theorem box12134_4_gram38_run0_eq : (box12134_4_gram34_right.bind (run row12134Orientation.signs 28 0x87a1a871874181a7a187a89487a38193a183a3918471a187a894917487a381739781847184baa89587a39580a8505098a3948193a0939031)) = box12134_4_gram38_run0 := by decide +kernel

private theorem box12134_4_gram38_run : box12134_4_gram34_right.bind (run row12134Orientation.signs 28 0x87a1a871874181a7a187a89487a38193a183a3918471a187a894917487a381739781847184baa89587a39580a8505098a3948193a0939031) = box12134_4_gram38_run0 :=
  box12134_4_gram38_run0_eq

def box12134_4_gram38 : Tree 12 := .close 28 0x87a1a871874181a7a187a89487a38193a183a3918471a187a894917487a381739781847184baa89587a39580a8505098a3948193a0939031
private theorem box12134_4_gram38_checked : box12134_4_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram38_run (by decide +kernel)

def box12134_4_gram34 : Tree 12 := .split 14 0x9174817397bab76575b487a397a5a895b49595ba54ba54b9b4a991a4 3 9 (64837470614226) box12134_4_gram35 box12134_4_gram38
private theorem box12134_4_gram34_checked : box12134_4_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram34_run box12134_4_gram34_left_eq box12134_4_gram34_right_eq box12134_4_gram35_checked box12134_4_gram38_checked

def box12134_4_gram18 : Tree 12 := .split 1 0x91a4 9 10 (158702531986860) box12134_4_gram19 box12134_4_gram34
private theorem box12134_4_gram18_checked : box12134_4_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram18_run box12134_4_gram18_left_eq box12134_4_gram18_right_eq box12134_4_gram19_checked box12134_4_gram34_checked

def box12134_4_gram2 : Tree 12 := .split 2 0x43a7a173 9 10 (111770001300543) box12134_4_gram3 box12134_4_gram18
theorem box12134_4_gram2_checked : box12134_4_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram2_run box12134_4_gram2_left_eq box12134_4_gram2_right_eq box12134_4_gram3_checked box12134_4_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
