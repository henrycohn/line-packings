module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

/-! # Gram checks for row 12134 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173))).map Grid.toRows)
private def box12134_11_gram2_run0 : Option (Grid 12) := box12134_11_gram2_run0Rows.map Grid.ofRows
private theorem box12134_11_gram2_run0_eq : (box12134_11_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173)) = box12134_11_gram2_run0 := by decide +kernel

private theorem box12134_11_gram2_run : box12134_11_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173) = box12134_11_gram2_run0 :=
  box12134_11_gram2_run0_eq

private def box12134_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram2_run0 0 0 9 10 (116858542213402) false).map Grid.toRows)
private def box12134_11_gram2_left : Option (Grid 12) := box12134_11_gram2_leftRows.map Grid.ofRows
private theorem box12134_11_gram2_left_eq : splitChild? row12134Orientation.signs box12134_11_gram2_run0 0 0 9 10 (116858542213402) false = box12134_11_gram2_left := by decide +kernel

private def box12134_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram2_run0 0 0 9 10 (116858542213402) true).map Grid.toRows)
private def box12134_11_gram2_right : Option (Grid 12) := box12134_11_gram2_rightRows.map Grid.ofRows
private theorem box12134_11_gram2_right_eq : splitChild? row12134Orientation.signs box12134_11_gram2_run0 0 0 9 10 (116858542213402) true = box12134_11_gram2_right := by decide +kernel

private def box12134_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_11_gram3_run0 : Option (Grid 12) := box12134_11_gram3_run0Rows.map Grid.ofRows
private theorem box12134_11_gram3_run0_eq : (box12134_11_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_11_gram3_run0 := by decide +kernel

private theorem box12134_11_gram3_run : box12134_11_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_11_gram3_run0 :=
  box12134_11_gram3_run0_eq

private def box12134_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram3_run0 0 0 3 9 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram3_left : Option (Grid 12) := box12134_11_gram3_leftRows.map Grid.ofRows
private theorem box12134_11_gram3_left_eq : splitChild? row12134Orientation.signs box12134_11_gram3_run0 0 0 3 9 (71177256309250) false = box12134_11_gram3_left := by decide +kernel

private def box12134_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram3_run0 0 0 3 9 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram3_right : Option (Grid 12) := box12134_11_gram3_rightRows.map Grid.ofRows
private theorem box12134_11_gram3_right_eq : splitChild? row12134Orientation.signs box12134_11_gram3_run0 0 0 3 9 (71177256309250) true = box12134_11_gram3_right := by decide +kernel

private theorem box12134_11_gram4_run : box12134_11_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram3_left

private def box12134_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram3_left 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box12134_11_gram4_left : Option (Grid 12) := box12134_11_gram4_leftRows.map Grid.ofRows
private theorem box12134_11_gram4_left_eq : splitChild? row12134Orientation.signs box12134_11_gram3_left 0 0 3 10 (-162539828117555) false = box12134_11_gram4_left := by decide +kernel

private def box12134_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram3_left 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box12134_11_gram4_right : Option (Grid 12) := box12134_11_gram4_rightRows.map Grid.ofRows
private theorem box12134_11_gram4_right_eq : splitChild? row12134Orientation.signs box12134_11_gram3_left 0 0 3 10 (-162539828117555) true = box12134_11_gram4_right := by decide +kernel

private def box12134_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram4_left.bind (run row12134Orientation.signs 24 0xa9747493a9739743974197ba91a7b79471949783a943b4a9a39487a3a893a943914343a791a4a394a873a173a94343a1))).map Grid.toRows)
private def box12134_11_gram5_run0 : Option (Grid 12) := box12134_11_gram5_run0Rows.map Grid.ofRows
private theorem box12134_11_gram5_run0_eq : (box12134_11_gram4_left.bind (run row12134Orientation.signs 24 0xa9747493a9739743974197ba91a7b79471949783a943b4a9a39487a3a893a943914343a791a4a394a873a173a94343a1)) = box12134_11_gram5_run0 := by decide +kernel

private theorem box12134_11_gram5_run : box12134_11_gram4_left.bind (run row12134Orientation.signs 24 0xa9747493a9739743974197ba91a7b79471949783a943b4a9a39487a3a893a943914343a791a4a394a873a173a94343a1) = box12134_11_gram5_run0 :=
  box12134_11_gram5_run0_eq

def box12134_11_gram5 : Tree 12 := .close 24 0xa9747493a9739743974197ba91a7b79471949783a943b4a9a39487a3a893a943914343a791a4a394a873a173a94343a1
private theorem box12134_11_gram5_checked : box12134_11_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram5_run (by decide +kernel)

private def box12134_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_11_gram6_run0 : Option (Grid 12) := box12134_11_gram6_run0Rows.map Grid.ofRows
private theorem box12134_11_gram6_run0_eq : (box12134_11_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_11_gram6_run0 := by decide +kernel

private theorem box12134_11_gram6_run : box12134_11_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_11_gram6_run0 :=
  box12134_11_gram6_run0_eq

private def box12134_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram6_run0 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram6_left : Option (Grid 12) := box12134_11_gram6_leftRows.map Grid.ofRows
private theorem box12134_11_gram6_left_eq : splitChild? row12134Orientation.signs box12134_11_gram6_run0 0 0 9 10 (71177256309250) false = box12134_11_gram6_left := by decide +kernel

private def box12134_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram6_run0 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram6_right : Option (Grid 12) := box12134_11_gram6_rightRows.map Grid.ofRows
private theorem box12134_11_gram6_right_eq : splitChild? row12134Orientation.signs box12134_11_gram6_run0 0 0 9 10 (71177256309250) true = box12134_11_gram6_right := by decide +kernel

private def box12134_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_11_gram7_run0 : Option (Grid 12) := box12134_11_gram7_run0Rows.map Grid.ofRows
private theorem box12134_11_gram7_run0_eq : (box12134_11_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_11_gram7_run0 := by decide +kernel

private theorem box12134_11_gram7_run : box12134_11_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_11_gram7_run0 :=
  box12134_11_gram7_run0_eq

def box12134_11_gram7 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_11_gram7_checked : box12134_11_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram7_run (by decide +kernel)

private def box12134_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram6_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b394a39443b9b3a7b7949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_11_gram8_run0 : Option (Grid 12) := box12134_11_gram8_run0Rows.map Grid.ofRows
private theorem box12134_11_gram8_run0_eq : (box12134_11_gram6_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b394a39443b9b3a7b7949783b4a943a987a3a893)) = box12134_11_gram8_run0 := by decide +kernel

private theorem box12134_11_gram8_run : box12134_11_gram6_right.bind (run row12134Orientation.signs 12 0xb3a9b3a7b394a39443b9b3a7b7949783b4a943a987a3a893) = box12134_11_gram8_run0 :=
  box12134_11_gram8_run0_eq

def box12134_11_gram8 : Tree 12 := .close 12 0xb3a9b3a7b394a39443b9b3a7b7949783b4a943a987a3a893
private theorem box12134_11_gram8_checked : box12134_11_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram8_run (by decide +kernel)

def box12134_11_gram6 : Tree 12 := .split 2 0x978387a3 9 10 (71177256309250) box12134_11_gram7 box12134_11_gram8
private theorem box12134_11_gram6_checked : box12134_11_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram6_run box12134_11_gram6_left_eq box12134_11_gram6_right_eq box12134_11_gram7_checked box12134_11_gram8_checked

def box12134_11_gram4 : Tree 12 := .split 0 0x0 3 10 (-162539828117555) box12134_11_gram5 box12134_11_gram6
private theorem box12134_11_gram4_checked : box12134_11_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram4_run box12134_11_gram4_left_eq box12134_11_gram4_right_eq box12134_11_gram5_checked box12134_11_gram6_checked

private theorem box12134_11_gram9_run : box12134_11_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram3_right

private def box12134_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram3_right 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box12134_11_gram9_left : Option (Grid 12) := box12134_11_gram9_leftRows.map Grid.ofRows
private theorem box12134_11_gram9_left_eq : splitChild? row12134Orientation.signs box12134_11_gram3_right 0 0 3 10 (-162539828117555) false = box12134_11_gram9_left := by decide +kernel

private def box12134_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram3_right 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box12134_11_gram9_right : Option (Grid 12) := box12134_11_gram9_rightRows.map Grid.ofRows
private theorem box12134_11_gram9_right_eq : splitChild? row12134Orientation.signs box12134_11_gram3_right 0 0 3 10 (-162539828117555) true = box12134_11_gram9_right := by decide +kernel

private def box12134_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram9_left.bind (run row12134Orientation.signs 19 0xb1a7b794b19491749183a1739743b4a971948174978381738743849343a791a487a3a873a173))).map Grid.toRows)
private def box12134_11_gram10_run0 : Option (Grid 12) := box12134_11_gram10_run0Rows.map Grid.ofRows
private theorem box12134_11_gram10_run0_eq : (box12134_11_gram9_left.bind (run row12134Orientation.signs 19 0xb1a7b794b19491749183a1739743b4a971948174978381738743849343a791a487a3a873a173)) = box12134_11_gram10_run0 := by decide +kernel

private theorem box12134_11_gram10_run : box12134_11_gram9_left.bind (run row12134Orientation.signs 19 0xb1a7b794b19491749183a1739743b4a971948174978381738743849343a791a487a3a873a173) = box12134_11_gram10_run0 :=
  box12134_11_gram10_run0_eq

def box12134_11_gram10 : Tree 12 := .close 19 0xb1a7b794b19491749183a1739743b4a971948174978381738743849343a791a487a3a873a173
private theorem box12134_11_gram10_checked : box12134_11_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram10_run (by decide +kernel)

private def box12134_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_11_gram11_run0 : Option (Grid 12) := box12134_11_gram11_run0Rows.map Grid.ofRows
private theorem box12134_11_gram11_run0_eq : (box12134_11_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_11_gram11_run0 := by decide +kernel

private theorem box12134_11_gram11_run : box12134_11_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_11_gram11_run0 :=
  box12134_11_gram11_run0_eq

private def box12134_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram11_run0 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram11_left : Option (Grid 12) := box12134_11_gram11_leftRows.map Grid.ofRows
private theorem box12134_11_gram11_left_eq : splitChild? row12134Orientation.signs box12134_11_gram11_run0 0 0 9 10 (71177256309250) false = box12134_11_gram11_left := by decide +kernel

private def box12134_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram11_run0 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram11_right : Option (Grid 12) := box12134_11_gram11_rightRows.map Grid.ofRows
private theorem box12134_11_gram11_right_eq : splitChild? row12134Orientation.signs box12134_11_gram11_run0 0 0 9 10 (71177256309250) true = box12134_11_gram11_right := by decide +kernel

private def box12134_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram11_left.bind (run row12134Orientation.signs 24 0xa3b9b3a9b3a793a7a397a9b4b7949783b4a987a3a397a9b4a8b484939783b4a943a9a9b4b39487a3b4a943a9a39797a4))).map Grid.toRows)
private def box12134_11_gram12_run0 : Option (Grid 12) := box12134_11_gram12_run0Rows.map Grid.ofRows
private theorem box12134_11_gram12_run0_eq : (box12134_11_gram11_left.bind (run row12134Orientation.signs 24 0xa3b9b3a9b3a793a7a397a9b4b7949783b4a987a3a397a9b4a8b484939783b4a943a9a9b4b39487a3b4a943a9a39797a4)) = box12134_11_gram12_run0 := by decide +kernel

private theorem box12134_11_gram12_run : box12134_11_gram11_left.bind (run row12134Orientation.signs 24 0xa3b9b3a9b3a793a7a397a9b4b7949783b4a987a3a397a9b4a8b484939783b4a943a9a9b4b39487a3b4a943a9a39797a4) = box12134_11_gram12_run0 :=
  box12134_11_gram12_run0_eq

def box12134_11_gram12 : Tree 12 := .close 24 0xa3b9b3a9b3a793a7a397a9b4b7949783b4a987a3a397a9b4a8b484939783b4a943a9a9b4b39487a3b4a943a9a39797a4
private theorem box12134_11_gram12_checked : box12134_11_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram12_run (by decide +kernel)

private def box12134_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram13_run0 : Option (Grid 12) := box12134_11_gram13_run0Rows.map Grid.ofRows
private theorem box12134_11_gram13_run0_eq : (box12134_11_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram13_run0 := by decide +kernel

private theorem box12134_11_gram13_run : box12134_11_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram13_run0 :=
  box12134_11_gram13_run0_eq

private def box12134_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram13_run0 0 0 3 9 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram13_left : Option (Grid 12) := box12134_11_gram13_leftRows.map Grid.ofRows
private theorem box12134_11_gram13_left_eq : splitChild? row12134Orientation.signs box12134_11_gram13_run0 0 0 3 9 (94017899261326) false = box12134_11_gram13_left := by decide +kernel

private def box12134_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram13_run0 0 0 3 9 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram13_right : Option (Grid 12) := box12134_11_gram13_rightRows.map Grid.ofRows
private theorem box12134_11_gram13_right_eq : splitChild? row12134Orientation.signs box12134_11_gram13_run0 0 0 3 9 (94017899261326) true = box12134_11_gram13_right := by decide +kernel

private def box12134_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram13_left.bind (run row12134Orientation.signs 15 0xb3a9b3a7b794b394a394b493a94343b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_11_gram14_run0 : Option (Grid 12) := box12134_11_gram14_run0Rows.map Grid.ofRows
private theorem box12134_11_gram14_run0_eq : (box12134_11_gram13_left.bind (run row12134Orientation.signs 15 0xb3a9b3a7b794b394a394b493a94343b9b3a7b794b394978343a987a3a893)) = box12134_11_gram14_run0 := by decide +kernel

private theorem box12134_11_gram14_run : box12134_11_gram13_left.bind (run row12134Orientation.signs 15 0xb3a9b3a7b794b394a394b493a94343b9b3a7b794b394978343a987a3a893) = box12134_11_gram14_run0 :=
  box12134_11_gram14_run0_eq

def box12134_11_gram14 : Tree 12 := .close 15 0xb3a9b3a7b794b394a394b493a94343b9b3a7b794b394978343a987a3a893
private theorem box12134_11_gram14_checked : box12134_11_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram14_run (by decide +kernel)

private theorem box12134_11_gram15_run : box12134_11_gram13_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram13_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram13_right

private def box12134_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram13_right 0 0 3 10 (-139699185165479) false).map Grid.toRows)
private def box12134_11_gram15_left : Option (Grid 12) := box12134_11_gram15_leftRows.map Grid.ofRows
private theorem box12134_11_gram15_left_eq : splitChild? row12134Orientation.signs box12134_11_gram13_right 0 0 3 10 (-139699185165479) false = box12134_11_gram15_left := by decide +kernel

private def box12134_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram13_right 0 0 3 10 (-139699185165479) true).map Grid.toRows)
private def box12134_11_gram15_right : Option (Grid 12) := box12134_11_gram15_rightRows.map Grid.ofRows
private theorem box12134_11_gram15_right_eq : splitChild? row12134Orientation.signs box12134_11_gram13_right 0 0 3 10 (-139699185165479) true = box12134_11_gram15_right := by decide +kernel

private def box12134_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram15_left.bind (run row12134Orientation.signs 11 0x843143b9b3a7b794817484939783817343a787a3a893))).map Grid.toRows)
private def box12134_11_gram16_run0 : Option (Grid 12) := box12134_11_gram16_run0Rows.map Grid.ofRows
private theorem box12134_11_gram16_run0_eq : (box12134_11_gram15_left.bind (run row12134Orientation.signs 11 0x843143b9b3a7b794817484939783817343a787a3a893)) = box12134_11_gram16_run0 := by decide +kernel

private theorem box12134_11_gram16_run : box12134_11_gram15_left.bind (run row12134Orientation.signs 11 0x843143b9b3a7b794817484939783817343a787a3a893) = box12134_11_gram16_run0 :=
  box12134_11_gram16_run0_eq

def box12134_11_gram16 : Tree 12 := .close 11 0x843143b9b3a7b794817484939783817343a787a3a893
private theorem box12134_11_gram16_checked : box12134_11_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram16_run (by decide +kernel)

private def box12134_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram15_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_11_gram17_run0 : Option (Grid 12) := box12134_11_gram17_run0Rows.map Grid.ofRows
private theorem box12134_11_gram17_run0_eq : (box12134_11_gram15_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_11_gram17_run0 := by decide +kernel

private theorem box12134_11_gram17_run : box12134_11_gram15_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_11_gram17_run0 :=
  box12134_11_gram17_run0_eq

def box12134_11_gram17 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_11_gram17_checked : box12134_11_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram17_run (by decide +kernel)

def box12134_11_gram15 : Tree 12 := .split 0 0x0 3 10 (-139699185165479) box12134_11_gram16 box12134_11_gram17
private theorem box12134_11_gram15_checked : box12134_11_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram15_run box12134_11_gram15_left_eq box12134_11_gram15_right_eq box12134_11_gram16_checked box12134_11_gram17_checked

def box12134_11_gram13 : Tree 12 := .split 1 0xb4a9 3 9 (94017899261326) box12134_11_gram14 box12134_11_gram15
private theorem box12134_11_gram13_checked : box12134_11_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram13_run box12134_11_gram13_left_eq box12134_11_gram13_right_eq box12134_11_gram14_checked box12134_11_gram15_checked

def box12134_11_gram11 : Tree 12 := .split 2 0x978387a3 9 10 (71177256309250) box12134_11_gram12 box12134_11_gram13
private theorem box12134_11_gram11_checked : box12134_11_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram11_run box12134_11_gram11_left_eq box12134_11_gram11_right_eq box12134_11_gram12_checked box12134_11_gram13_checked

def box12134_11_gram9 : Tree 12 := .split 0 0x0 3 10 (-162539828117555) box12134_11_gram10 box12134_11_gram11
private theorem box12134_11_gram9_checked : box12134_11_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram9_run box12134_11_gram9_left_eq box12134_11_gram9_right_eq box12134_11_gram10_checked box12134_11_gram11_checked

def box12134_11_gram3 : Tree 12 := .split 1 0x97a4 3 9 (71177256309250) box12134_11_gram4 box12134_11_gram9
private theorem box12134_11_gram3_checked : box12134_11_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram3_run box12134_11_gram3_left_eq box12134_11_gram3_right_eq box12134_11_gram4_checked box12134_11_gram9_checked

private def box12134_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_11_gram18_run0 : Option (Grid 12) := box12134_11_gram18_run0Rows.map Grid.ofRows
private theorem box12134_11_gram18_run0_eq : (box12134_11_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_11_gram18_run0 := by decide +kernel

private theorem box12134_11_gram18_run : box12134_11_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_11_gram18_run0 :=
  box12134_11_gram18_run0_eq

private def box12134_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram18_run0 0 0 9 10 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram18_left : Option (Grid 12) := box12134_11_gram18_leftRows.map Grid.ofRows
private theorem box12134_11_gram18_left_eq : splitChild? row12134Orientation.signs box12134_11_gram18_run0 0 0 9 10 (162539828117554) false = box12134_11_gram18_left := by decide +kernel

private def box12134_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram18_run0 0 0 9 10 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram18_right : Option (Grid 12) := box12134_11_gram18_rightRows.map Grid.ofRows
private theorem box12134_11_gram18_right_eq : splitChild? row12134Orientation.signs box12134_11_gram18_run0 0 0 9 10 (162539828117554) true = box12134_11_gram18_right := by decide +kernel

private def box12134_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram18_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_11_gram19_run0 : Option (Grid 12) := box12134_11_gram19_run0Rows.map Grid.ofRows
private theorem box12134_11_gram19_run0_eq : (box12134_11_gram18_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_11_gram19_run0 := by decide +kernel

private theorem box12134_11_gram19_run : box12134_11_gram18_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_11_gram19_run0 :=
  box12134_11_gram19_run0_eq

private def box12134_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram19_run0 0 0 3 9 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram19_left : Option (Grid 12) := box12134_11_gram19_leftRows.map Grid.ofRows
private theorem box12134_11_gram19_left_eq : splitChild? row12134Orientation.signs box12134_11_gram19_run0 0 0 3 9 (71177256309250) false = box12134_11_gram19_left := by decide +kernel

private def box12134_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram19_run0 0 0 3 9 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram19_right : Option (Grid 12) := box12134_11_gram19_rightRows.map Grid.ofRows
private theorem box12134_11_gram19_right_eq : splitChild? row12134Orientation.signs box12134_11_gram19_run0 0 0 3 9 (71177256309250) true = box12134_11_gram19_right := by decide +kernel

private def box12134_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram19_left.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_11_gram20_run0 : Option (Grid 12) := box12134_11_gram20_run0Rows.map Grid.ofRows
private theorem box12134_11_gram20_run0_eq : (box12134_11_gram19_left.bind (run row12134Orientation.signs 1 0xa394)) = box12134_11_gram20_run0 := by decide +kernel

private theorem box12134_11_gram20_run : box12134_11_gram19_left.bind (run row12134Orientation.signs 1 0xa394) = box12134_11_gram20_run0 :=
  box12134_11_gram20_run0_eq

private def box12134_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram20_run0 0 0 3 10 (-151567718485414) false).map Grid.toRows)
private def box12134_11_gram20_left : Option (Grid 12) := box12134_11_gram20_leftRows.map Grid.ofRows
private theorem box12134_11_gram20_left_eq : splitChild? row12134Orientation.signs box12134_11_gram20_run0 0 0 3 10 (-151567718485414) false = box12134_11_gram20_left := by decide +kernel

private def box12134_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram20_run0 0 0 3 10 (-151567718485414) true).map Grid.toRows)
private def box12134_11_gram20_right : Option (Grid 12) := box12134_11_gram20_rightRows.map Grid.ofRows
private theorem box12134_11_gram20_right_eq : splitChild? row12134Orientation.signs box12134_11_gram20_run0 0 0 3 10 (-151567718485414) true = box12134_11_gram20_right := by decide +kernel

private def box12134_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram20_left.bind (run row12134Orientation.signs 17 0x974397a143ba4397b394917497ba43bab3a7b794b394978343a787a3a893a873a173))).map Grid.toRows)
private def box12134_11_gram21_run0 : Option (Grid 12) := box12134_11_gram21_run0Rows.map Grid.ofRows
private theorem box12134_11_gram21_run0_eq : (box12134_11_gram20_left.bind (run row12134Orientation.signs 17 0x974397a143ba4397b394917497ba43bab3a7b794b394978343a787a3a893a873a173)) = box12134_11_gram21_run0 := by decide +kernel

private theorem box12134_11_gram21_run : box12134_11_gram20_left.bind (run row12134Orientation.signs 17 0x974397a143ba4397b394917497ba43bab3a7b794b394978343a787a3a893a873a173) = box12134_11_gram21_run0 :=
  box12134_11_gram21_run0_eq

def box12134_11_gram21 : Tree 12 := .close 17 0x974397a143ba4397b394917497ba43bab3a7b794b394978343a787a3a893a873a173
private theorem box12134_11_gram21_checked : box12134_11_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram21_run (by decide +kernel)

private def box12134_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram20_right.bind (run row12134Orientation.signs 5 0x43bab3a7b39487a3a893))).map Grid.toRows)
private def box12134_11_gram22_run0 : Option (Grid 12) := box12134_11_gram22_run0Rows.map Grid.ofRows
private theorem box12134_11_gram22_run0_eq : (box12134_11_gram20_right.bind (run row12134Orientation.signs 5 0x43bab3a7b39487a3a893)) = box12134_11_gram22_run0 := by decide +kernel

private theorem box12134_11_gram22_run : box12134_11_gram20_right.bind (run row12134Orientation.signs 5 0x43bab3a7b39487a3a893) = box12134_11_gram22_run0 :=
  box12134_11_gram22_run0_eq

private def box12134_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram22_run0 0 0 3 9 (48336613357174) false).map Grid.toRows)
private def box12134_11_gram22_left : Option (Grid 12) := box12134_11_gram22_leftRows.map Grid.ofRows
private theorem box12134_11_gram22_left_eq : splitChild? row12134Orientation.signs box12134_11_gram22_run0 0 0 3 9 (48336613357174) false = box12134_11_gram22_left := by decide +kernel

private def box12134_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram22_run0 0 0 3 9 (48336613357174) true).map Grid.toRows)
private def box12134_11_gram22_right : Option (Grid 12) := box12134_11_gram22_rightRows.map Grid.ofRows
private theorem box12134_11_gram22_right_eq : splitChild? row12134Orientation.signs box12134_11_gram22_run0 0 0 3 9 (48336613357174) true = box12134_11_gram22_right := by decide +kernel

private def box12134_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram22_left.bind (run row12134Orientation.signs 4 0x43b9b3a7b7949783))).map Grid.toRows)
private def box12134_11_gram23_run0 : Option (Grid 12) := box12134_11_gram23_run0Rows.map Grid.ofRows
private theorem box12134_11_gram23_run0_eq : (box12134_11_gram22_left.bind (run row12134Orientation.signs 4 0x43b9b3a7b7949783)) = box12134_11_gram23_run0 := by decide +kernel

private theorem box12134_11_gram23_run : box12134_11_gram22_left.bind (run row12134Orientation.signs 4 0x43b9b3a7b7949783) = box12134_11_gram23_run0 :=
  box12134_11_gram23_run0_eq

def box12134_11_gram23 : Tree 12 := .close 4 0x43b9b3a7b7949783
private theorem box12134_11_gram23_checked : box12134_11_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram23_run (by decide +kernel)

private def box12134_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram22_right.bind (run row12134Orientation.signs 4 0x43b9b3a7b7949783))).map Grid.toRows)
private def box12134_11_gram24_run0 : Option (Grid 12) := box12134_11_gram24_run0Rows.map Grid.ofRows
private theorem box12134_11_gram24_run0_eq : (box12134_11_gram22_right.bind (run row12134Orientation.signs 4 0x43b9b3a7b7949783)) = box12134_11_gram24_run0 := by decide +kernel

private theorem box12134_11_gram24_run : box12134_11_gram22_right.bind (run row12134Orientation.signs 4 0x43b9b3a7b7949783) = box12134_11_gram24_run0 :=
  box12134_11_gram24_run0_eq

def box12134_11_gram24 : Tree 12 := .close 4 0x43b9b3a7b7949783
private theorem box12134_11_gram24_checked : box12134_11_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram24_run (by decide +kernel)

def box12134_11_gram22 : Tree 12 := .split 5 0x43bab3a7b39487a3a893 3 9 (48336613357174) box12134_11_gram23 box12134_11_gram24
private theorem box12134_11_gram22_checked : box12134_11_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram22_run box12134_11_gram22_left_eq box12134_11_gram22_right_eq box12134_11_gram23_checked box12134_11_gram24_checked

def box12134_11_gram20 : Tree 12 := .split 1 0xa394 3 10 (-151567718485414) box12134_11_gram21 box12134_11_gram22
private theorem box12134_11_gram20_checked : box12134_11_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram20_run box12134_11_gram20_left_eq box12134_11_gram20_right_eq box12134_11_gram21_checked box12134_11_gram22_checked

private def box12134_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram19_right.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_11_gram25_run0 : Option (Grid 12) := box12134_11_gram25_run0Rows.map Grid.ofRows
private theorem box12134_11_gram25_run0_eq : (box12134_11_gram19_right.bind (run row12134Orientation.signs 1 0xa394)) = box12134_11_gram25_run0 := by decide +kernel

private theorem box12134_11_gram25_run : box12134_11_gram19_right.bind (run row12134Orientation.signs 1 0xa394) = box12134_11_gram25_run0 :=
  box12134_11_gram25_run0_eq

private def box12134_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram25_run0 0 0 3 10 (-155524155738845) false).map Grid.toRows)
private def box12134_11_gram25_left : Option (Grid 12) := box12134_11_gram25_leftRows.map Grid.ofRows
private theorem box12134_11_gram25_left_eq : splitChild? row12134Orientation.signs box12134_11_gram25_run0 0 0 3 10 (-155524155738845) false = box12134_11_gram25_left := by decide +kernel

private def box12134_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram25_run0 0 0 3 10 (-155524155738845) true).map Grid.toRows)
private def box12134_11_gram25_right : Option (Grid 12) := box12134_11_gram25_rightRows.map Grid.ofRows
private theorem box12134_11_gram25_right_eq : splitChild? row12134Orientation.signs box12134_11_gram25_run0 0 0 3 10 (-155524155738845) true = box12134_11_gram25_right := by decide +kernel

private def box12134_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram25_left.bind (run row12134Orientation.signs 16 0x974397417430431040737031403171949783708343a1a19487a391a3a893a873))).map Grid.toRows)
private def box12134_11_gram26_run0 : Option (Grid 12) := box12134_11_gram26_run0Rows.map Grid.ofRows
private theorem box12134_11_gram26_run0_eq : (box12134_11_gram25_left.bind (run row12134Orientation.signs 16 0x974397417430431040737031403171949783708343a1a19487a391a3a893a873)) = box12134_11_gram26_run0 := by decide +kernel

private theorem box12134_11_gram26_run : box12134_11_gram25_left.bind (run row12134Orientation.signs 16 0x974397417430431040737031403171949783708343a1a19487a391a3a893a873) = box12134_11_gram26_run0 :=
  box12134_11_gram26_run0_eq

def box12134_11_gram26 : Tree 12 := .close 16 0x974397417430431040737031403171949783708343a1a19487a391a3a893a873
private theorem box12134_11_gram26_checked : box12134_11_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram26_run (by decide +kernel)

private theorem box12134_11_gram27_run : box12134_11_gram25_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram25_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram25_right

private def box12134_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram25_right 0 0 3 9 (94017899261326) false).map Grid.toRows)
private def box12134_11_gram27_left : Option (Grid 12) := box12134_11_gram27_leftRows.map Grid.ofRows
private theorem box12134_11_gram27_left_eq : splitChild? row12134Orientation.signs box12134_11_gram25_right 0 0 3 9 (94017899261326) false = box12134_11_gram27_left := by decide +kernel

private def box12134_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram25_right 0 0 3 9 (94017899261326) true).map Grid.toRows)
private def box12134_11_gram27_right : Option (Grid 12) := box12134_11_gram27_rightRows.map Grid.ofRows
private theorem box12134_11_gram27_right_eq : splitChild? row12134Orientation.signs box12134_11_gram25_right 0 0 3 9 (94017899261326) true = box12134_11_gram27_right := by decide +kernel

private def box12134_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram27_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_11_gram28_run0 : Option (Grid 12) := box12134_11_gram28_run0Rows.map Grid.ofRows
private theorem box12134_11_gram28_run0_eq : (box12134_11_gram27_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_11_gram28_run0 := by decide +kernel

private theorem box12134_11_gram28_run : box12134_11_gram27_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_11_gram28_run0 :=
  box12134_11_gram28_run0_eq

private def box12134_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram28_run0 0 0 9 10 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram28_left : Option (Grid 12) := box12134_11_gram28_leftRows.map Grid.ofRows
private theorem box12134_11_gram28_left_eq : splitChild? row12134Orientation.signs box12134_11_gram28_run0 0 0 9 10 (139699185165478) false = box12134_11_gram28_left := by decide +kernel

private def box12134_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram28_run0 0 0 9 10 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram28_right : Option (Grid 12) := box12134_11_gram28_rightRows.map Grid.ofRows
private theorem box12134_11_gram28_right_eq : splitChild? row12134Orientation.signs box12134_11_gram28_run0 0 0 9 10 (139699185165478) true = box12134_11_gram28_right := by decide +kernel

private def box12134_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram28_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497ba43bab4a9))).map Grid.toRows)
private def box12134_11_gram29_run0 : Option (Grid 12) := box12134_11_gram29_run0Rows.map Grid.ofRows
private theorem box12134_11_gram29_run0_eq : (box12134_11_gram28_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497ba43bab4a9)) = box12134_11_gram29_run0 := by decide +kernel

private theorem box12134_11_gram29_run : box12134_11_gram28_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497ba43bab4a9) = box12134_11_gram29_run0 :=
  box12134_11_gram29_run0_eq

def box12134_11_gram29 : Tree 12 := .close 7 0xb3a9b3a7b794b39497ba43bab4a9
private theorem box12134_11_gram29_checked : box12134_11_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram29_run (by decide +kernel)

private def box12134_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram28_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893))).map Grid.toRows)
private def box12134_11_gram30_run0 : Option (Grid 12) := box12134_11_gram30_run0Rows.map Grid.ofRows
private theorem box12134_11_gram30_run0_eq : (box12134_11_gram28_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893)) = box12134_11_gram30_run0 := by decide +kernel

private theorem box12134_11_gram30_run : box12134_11_gram28_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893) = box12134_11_gram30_run0 :=
  box12134_11_gram30_run0_eq

def box12134_11_gram30 : Tree 12 := .close 8 0x43b9b3a7b794b3949783b4a987a3a893
private theorem box12134_11_gram30_checked : box12134_11_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram30_run (by decide +kernel)

def box12134_11_gram28 : Tree 12 := .split 3 0x978387a3a893 9 10 (139699185165478) box12134_11_gram29 box12134_11_gram30
private theorem box12134_11_gram28_checked : box12134_11_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram28_run box12134_11_gram28_left_eq box12134_11_gram28_right_eq box12134_11_gram29_checked box12134_11_gram30_checked

private def box12134_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram27_right.bind (run row12134Orientation.signs 9 0x918390a3a07390317083817387a3a8938193))).map Grid.toRows)
private def box12134_11_gram31_run0 : Option (Grid 12) := box12134_11_gram31_run0Rows.map Grid.ofRows
private theorem box12134_11_gram31_run0_eq : (box12134_11_gram27_right.bind (run row12134Orientation.signs 9 0x918390a3a07390317083817387a3a8938193)) = box12134_11_gram31_run0 := by decide +kernel

private theorem box12134_11_gram31_run : box12134_11_gram27_right.bind (run row12134Orientation.signs 9 0x918390a3a07390317083817387a3a8938193) = box12134_11_gram31_run0 :=
  box12134_11_gram31_run0_eq

private def box12134_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram31_run0 0 0 9 10 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram31_left : Option (Grid 12) := box12134_11_gram31_leftRows.map Grid.ofRows
private theorem box12134_11_gram31_left_eq : splitChild? row12134Orientation.signs box12134_11_gram31_run0 0 0 9 10 (139699185165478) false = box12134_11_gram31_left := by decide +kernel

private def box12134_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram31_run0 0 0 9 10 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram31_right : Option (Grid 12) := box12134_11_gram31_rightRows.map Grid.ofRows
private theorem box12134_11_gram31_right_eq : splitChild? row12134Orientation.signs box12134_11_gram31_run0 0 0 9 10 (139699185165478) true = box12134_11_gram31_right := by decide +kernel

private def box12134_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram31_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9))).map Grid.toRows)
private def box12134_11_gram32_run0 : Option (Grid 12) := box12134_11_gram32_run0Rows.map Grid.ofRows
private theorem box12134_11_gram32_run0_eq : (box12134_11_gram31_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9)) = box12134_11_gram32_run0 := by decide +kernel

private theorem box12134_11_gram32_run : box12134_11_gram31_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9) = box12134_11_gram32_run0 :=
  box12134_11_gram32_run0_eq

def box12134_11_gram32 : Tree 12 := .close 8 0x943143b9b3a7b7949174978397bab4a9
private theorem box12134_11_gram32_checked : box12134_11_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram32_run (by decide +kernel)

private def box12134_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram31_right.bind (run row12134Orientation.signs 14 0x917497839183817387a1a87181a0a89091a4a19487a390a3a093a890))).map Grid.toRows)
private def box12134_11_gram33_run0 : Option (Grid 12) := box12134_11_gram33_run0Rows.map Grid.ofRows
private theorem box12134_11_gram33_run0_eq : (box12134_11_gram31_right.bind (run row12134Orientation.signs 14 0x917497839183817387a1a87181a0a89091a4a19487a390a3a093a890)) = box12134_11_gram33_run0 := by decide +kernel

private theorem box12134_11_gram33_run : box12134_11_gram31_right.bind (run row12134Orientation.signs 14 0x917497839183817387a1a87181a0a89091a4a19487a390a3a093a890) = box12134_11_gram33_run0 :=
  box12134_11_gram33_run0_eq

def box12134_11_gram33 : Tree 12 := .close 14 0x917497839183817387a1a87181a0a89091a4a19487a390a3a093a890
private theorem box12134_11_gram33_checked : box12134_11_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram33_run (by decide +kernel)

def box12134_11_gram31 : Tree 12 := .split 9 0x918390a3a07390317083817387a3a8938193 9 10 (139699185165478) box12134_11_gram32 box12134_11_gram33
private theorem box12134_11_gram31_checked : box12134_11_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram31_run box12134_11_gram31_left_eq box12134_11_gram31_right_eq box12134_11_gram32_checked box12134_11_gram33_checked

def box12134_11_gram27 : Tree 12 := .split 0 0x0 3 9 (94017899261326) box12134_11_gram28 box12134_11_gram31
private theorem box12134_11_gram27_checked : box12134_11_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram27_run box12134_11_gram27_left_eq box12134_11_gram27_right_eq box12134_11_gram28_checked box12134_11_gram31_checked

def box12134_11_gram25 : Tree 12 := .split 1 0xa394 3 10 (-155524155738845) box12134_11_gram26 box12134_11_gram27
private theorem box12134_11_gram25_checked : box12134_11_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram25_run box12134_11_gram25_left_eq box12134_11_gram25_right_eq box12134_11_gram26_checked box12134_11_gram27_checked

def box12134_11_gram19 : Tree 12 := .split 2 0x97bab4a9 3 9 (71177256309250) box12134_11_gram20 box12134_11_gram25
private theorem box12134_11_gram19_checked : box12134_11_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram19_run box12134_11_gram19_left_eq box12134_11_gram19_right_eq box12134_11_gram20_checked box12134_11_gram25_checked

private def box12134_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram18_right.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba97a85098a387b765917487a3903197ba75a997a8a387b76575b4917487a397baa38797a5a895b495b76575b487a395ba54ba54b9b4a984a9a89595a491a4a394))).map Grid.toRows)
private def box12134_11_gram34_run0 : Option (Grid 12) := box12134_11_gram34_run0Rows.map Grid.ofRows
private theorem box12134_11_gram34_run0_eq : (box12134_11_gram18_right.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba97a85098a387b765917487a3903197ba75a997a8a387b76575b4917487a397baa38797a5a895b495b76575b487a395ba54ba54b9b4a984a9a89595a491a4a394)) = box12134_11_gram34_run0 := by decide +kernel

private def box12134_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram34_run0.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba))).map Grid.toRows)
private def box12134_11_gram34_run32 : Option (Grid 12) := box12134_11_gram34_run32Rows.map Grid.ofRows
private theorem box12134_11_gram34_run32_eq : (box12134_11_gram34_run0.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba)) = box12134_11_gram34_run32 := by decide +kernel

private def box12134_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram34_run32.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba))).map Grid.toRows)
private def box12134_11_gram34_run64 : Option (Grid 12) := box12134_11_gram34_run64Rows.map Grid.ofRows
private theorem box12134_11_gram34_run64_eq : (box12134_11_gram34_run32.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba)) = box12134_11_gram34_run64 := by decide +kernel

private def box12134_11_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram34_run64.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a083))).map Grid.toRows)
private def box12134_11_gram34_run96 : Option (Grid 12) := box12134_11_gram34_run96Rows.map Grid.ofRows
private theorem box12134_11_gram34_run96_eq : (box12134_11_gram34_run64.bind (run row12134Orientation.signs 32 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a083)) = box12134_11_gram34_run96 := by decide +kernel

private def box12134_11_gram34_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram34_run96.bind (run row12134Orientation.signs 15 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b265))).map Grid.toRows)
private def box12134_11_gram34_run128 : Option (Grid 12) := box12134_11_gram34_run128Rows.map Grid.ofRows
private theorem box12134_11_gram34_run128_eq : (box12134_11_gram34_run96.bind (run row12134Orientation.signs 15 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b265)) = box12134_11_gram34_run128 := by decide +kernel

private theorem box12134_11_gram34_run : box12134_11_gram18_right.bind (run row12134Orientation.signs 143 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba97a85098a387b765917487a3903197ba75a997a8a387b76575b4917487a397baa38797a5a895b495b76575b487a395ba54ba54b9b4a984a9a89595a491a4a394) = box12134_11_gram34_run128 :=
  run_from_eq row12134Orientation.signs 32 111 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba97a85098a387b765917487a3903197ba75a997a8a387b76575b4917487a397baa38797a5a895b495b76575b487a395ba54ba54b9b4a984a9a89595a491a4a394 box12134_11_gram34_run0_eq (run_from_eq row12134Orientation.signs 32 79 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba box12134_11_gram34_run32_eq (run_from_eq row12134Orientation.signs 32 47 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba box12134_11_gram34_run64_eq (run_from_eq row12134Orientation.signs 32 15 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a083 box12134_11_gram34_run96_eq (box12134_11_gram34_run128_eq))))

def box12134_11_gram34 : Tree 12 := .close 143 0xb321b350b150b5302130b31053a95098519793b53295b195b0959085b2659174b1a3507365b2b0625132b3a19271b23190319580213097ba95a853a870a8b3a7a38797a5a8953295b19560957285a0859085b765917487a3b1a35183a08381736052b3a19231903195809650213097ba75a995a853a85098b3a7a38797a5a8953295b195b765b1949174b05487a35193a1835183817390314031958097ba43ba54b975a953a85098b3a7a38792b597a5a8959085b765b0a48194917487a3a08390314031958043ba75a9b3a7a38796b597a5a895917487a39031958097ba97a85098a387b765917487a3903197ba75a997a8a387b76575b4917487a397baa38797a5a895b495b76575b487a395ba54ba54b9b4a984a9a89595a491a4a394
private theorem box12134_11_gram34_checked : box12134_11_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram34_run (by decide +kernel)

def box12134_11_gram18 : Tree 12 := .split 1 0x91a4 9 10 (162539828117554) box12134_11_gram19 box12134_11_gram34
private theorem box12134_11_gram18_checked : box12134_11_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram18_run box12134_11_gram18_left_eq box12134_11_gram18_right_eq box12134_11_gram19_checked box12134_11_gram34_checked

def box12134_11_gram2 : Tree 12 := .split 2 0x43a7a173 9 10 (116858542213402) box12134_11_gram3 box12134_11_gram18
theorem box12134_11_gram2_checked : box12134_11_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram2_run box12134_11_gram2_left_eq box12134_11_gram2_right_eq box12134_11_gram3_checked box12134_11_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
