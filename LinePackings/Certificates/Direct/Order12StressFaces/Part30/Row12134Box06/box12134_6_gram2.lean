module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram1_left.bind (run row12134Orientation.signs 3 0x403143a7a173))).map Grid.toRows)
private def box12134_6_gram2_run0 : Option (Grid 12) := box12134_6_gram2_run0Rows.map Grid.ofRows
private theorem box12134_6_gram2_run0_eq : (box12134_6_gram1_left.bind (run row12134Orientation.signs 3 0x403143a7a173)) = box12134_6_gram2_run0 := by decide +kernel

private theorem box12134_6_gram2_run : box12134_6_gram1_left.bind (run row12134Orientation.signs 3 0x403143a7a173) = box12134_6_gram2_run0 :=
  box12134_6_gram2_run0_eq

private def box12134_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram2_run0 0 0 9 10 (113219021286510) false).map Grid.toRows)
private def box12134_6_gram2_left : Option (Grid 12) := box12134_6_gram2_leftRows.map Grid.ofRows
private theorem box12134_6_gram2_left_eq : splitChild? row12134Orientation.signs box12134_6_gram2_run0 0 0 9 10 (113219021286510) false = box12134_6_gram2_left := by decide +kernel

private def box12134_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram2_run0 0 0 9 10 (113219021286510) true).map Grid.toRows)
private def box12134_6_gram2_right : Option (Grid 12) := box12134_6_gram2_rightRows.map Grid.ofRows
private theorem box12134_6_gram2_right_eq : splitChild? row12134Orientation.signs box12134_6_gram2_run0 0 0 9 10 (113219021286510) true = box12134_6_gram2_right := by decide +kernel

private def box12134_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_6_gram3_run0 : Option (Grid 12) := box12134_6_gram3_run0Rows.map Grid.ofRows
private theorem box12134_6_gram3_run0_eq : (box12134_6_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_6_gram3_run0 := by decide +kernel

private theorem box12134_6_gram3_run : box12134_6_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_6_gram3_run0 :=
  box12134_6_gram3_run0_eq

private def box12134_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram3_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram3_left : Option (Grid 12) := box12134_6_gram3_leftRows.map Grid.ofRows
private theorem box12134_6_gram3_left_eq : splitChild? row12134Orientation.signs box12134_6_gram3_run0 0 0 3 9 (66641564686244) false = box12134_6_gram3_left := by decide +kernel

private def box12134_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram3_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram3_right : Option (Grid 12) := box12134_6_gram3_rightRows.map Grid.ofRows
private theorem box12134_6_gram3_right_eq : splitChild? row12134Orientation.signs box12134_6_gram3_run0 0 0 3 9 (66641564686244) true = box12134_6_gram3_right := by decide +kernel

private theorem box12134_6_gram4_run : box12134_6_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram3_left

private def box12134_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram3_left 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box12134_6_gram4_left : Option (Grid 12) := box12134_6_gram4_leftRows.map Grid.ofRows
private theorem box12134_6_gram4_left_eq : splitChild? row12134Orientation.signs box12134_6_gram3_left 0 0 3 10 (-159796477886777) false = box12134_6_gram4_left := by decide +kernel

private def box12134_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram3_left 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box12134_6_gram4_right : Option (Grid 12) := box12134_6_gram4_rightRows.map Grid.ofRows
private theorem box12134_6_gram4_right_eq : splitChild? row12134Orientation.signs box12134_6_gram3_left 0 0 3 10 (-159796477886777) true = box12134_6_gram4_right := by decide +kernel

private def box12134_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram4_left.bind (run row12134Orientation.signs 9 0xb7949783a9439143b4a943a787a3a873a173))).map Grid.toRows)
private def box12134_6_gram5_run0 : Option (Grid 12) := box12134_6_gram5_run0Rows.map Grid.ofRows
private theorem box12134_6_gram5_run0_eq : (box12134_6_gram4_left.bind (run row12134Orientation.signs 9 0xb7949783a9439143b4a943a787a3a873a173)) = box12134_6_gram5_run0 := by decide +kernel

private theorem box12134_6_gram5_run : box12134_6_gram4_left.bind (run row12134Orientation.signs 9 0xb7949783a9439143b4a943a787a3a873a173) = box12134_6_gram5_run0 :=
  box12134_6_gram5_run0_eq

private def box12134_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram5_run0 0 0 9 10 (78320267948108) false).map Grid.toRows)
private def box12134_6_gram5_left : Option (Grid 12) := box12134_6_gram5_leftRows.map Grid.ofRows
private theorem box12134_6_gram5_left_eq : splitChild? row12134Orientation.signs box12134_6_gram5_run0 0 0 9 10 (78320267948108) false = box12134_6_gram5_left := by decide +kernel

private def box12134_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram5_run0 0 0 9 10 (78320267948108) true).map Grid.toRows)
private def box12134_6_gram5_right : Option (Grid 12) := box12134_6_gram5_rightRows.map Grid.ofRows
private theorem box12134_6_gram5_right_eq : splitChild? row12134Orientation.signs box12134_6_gram5_run0 0 0 9 10 (78320267948108) true = box12134_6_gram5_right := by decide +kernel

private def box12134_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram5_left.bind (run row12134Orientation.signs 3 0xa39797a4a394))).map Grid.toRows)
private def box12134_6_gram6_run0 : Option (Grid 12) := box12134_6_gram6_run0Rows.map Grid.ofRows
private theorem box12134_6_gram6_run0_eq : (box12134_6_gram5_left.bind (run row12134Orientation.signs 3 0xa39797a4a394)) = box12134_6_gram6_run0 := by decide +kernel

private theorem box12134_6_gram6_run : box12134_6_gram5_left.bind (run row12134Orientation.signs 3 0xa39797a4a394) = box12134_6_gram6_run0 :=
  box12134_6_gram6_run0_eq

def box12134_6_gram6 : Tree 12 := .close 3 0xa39797a4a394
private theorem box12134_6_gram6_checked : box12134_6_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram6_run (by decide +kernel)

private def box12134_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram5_right.bind (run row12134Orientation.signs 8 0x917474939783974197ba91a787a3a893))).map Grid.toRows)
private def box12134_6_gram7_run0 : Option (Grid 12) := box12134_6_gram7_run0Rows.map Grid.ofRows
private theorem box12134_6_gram7_run0_eq : (box12134_6_gram5_right.bind (run row12134Orientation.signs 8 0x917474939783974197ba91a787a3a893)) = box12134_6_gram7_run0 := by decide +kernel

private theorem box12134_6_gram7_run : box12134_6_gram5_right.bind (run row12134Orientation.signs 8 0x917474939783974197ba91a787a3a893) = box12134_6_gram7_run0 :=
  box12134_6_gram7_run0_eq

def box12134_6_gram7 : Tree 12 := .close 8 0x917474939783974197ba91a787a3a893
private theorem box12134_6_gram7_checked : box12134_6_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram7_run (by decide +kernel)

def box12134_6_gram5 : Tree 12 := .split 9 0xb7949783a9439143b4a943a787a3a873a173 9 10 (78320267948108) box12134_6_gram6 box12134_6_gram7
private theorem box12134_6_gram5_checked : box12134_6_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram5_run box12134_6_gram5_left_eq box12134_6_gram5_right_eq box12134_6_gram6_checked box12134_6_gram7_checked

private def box12134_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_6_gram8_run0 : Option (Grid 12) := box12134_6_gram8_run0Rows.map Grid.ofRows
private theorem box12134_6_gram8_run0_eq : (box12134_6_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_6_gram8_run0 := by decide +kernel

private theorem box12134_6_gram8_run : box12134_6_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_6_gram8_run0 :=
  box12134_6_gram8_run0_eq

private def box12134_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram8_run0 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram8_left : Option (Grid 12) := box12134_6_gram8_leftRows.map Grid.ofRows
private theorem box12134_6_gram8_left_eq : splitChild? row12134Orientation.signs box12134_6_gram8_run0 0 0 9 10 (66641564686244) false = box12134_6_gram8_left := by decide +kernel

private def box12134_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram8_run0 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram8_right : Option (Grid 12) := box12134_6_gram8_rightRows.map Grid.ofRows
private theorem box12134_6_gram8_right_eq : splitChild? row12134Orientation.signs box12134_6_gram8_run0 0 0 9 10 (66641564686244) true = box12134_6_gram8_right := by decide +kernel

private def box12134_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram8_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_6_gram9_run0 : Option (Grid 12) := box12134_6_gram9_run0Rows.map Grid.ofRows
private theorem box12134_6_gram9_run0_eq : (box12134_6_gram8_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_6_gram9_run0 := by decide +kernel

private theorem box12134_6_gram9_run : box12134_6_gram8_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_6_gram9_run0 :=
  box12134_6_gram9_run0_eq

def box12134_6_gram9 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_6_gram9_checked : box12134_6_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram9_run (by decide +kernel)

private def box12134_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram8_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b7949783b4a987a3a893))).map Grid.toRows)
private def box12134_6_gram10_run0 : Option (Grid 12) := box12134_6_gram10_run0Rows.map Grid.ofRows
private theorem box12134_6_gram10_run0_eq : (box12134_6_gram8_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b7949783b4a987a3a893)) = box12134_6_gram10_run0 := by decide +kernel

private theorem box12134_6_gram10_run : box12134_6_gram8_right.bind (run row12134Orientation.signs 8 0x304143b9b3a7b7949783b4a987a3a893) = box12134_6_gram10_run0 :=
  box12134_6_gram10_run0_eq

def box12134_6_gram10 : Tree 12 := .close 8 0x304143b9b3a7b7949783b4a987a3a893
private theorem box12134_6_gram10_checked : box12134_6_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram10_run (by decide +kernel)

def box12134_6_gram8 : Tree 12 := .split 2 0x978387a3 9 10 (66641564686244) box12134_6_gram9 box12134_6_gram10
private theorem box12134_6_gram8_checked : box12134_6_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram8_run box12134_6_gram8_left_eq box12134_6_gram8_right_eq box12134_6_gram9_checked box12134_6_gram10_checked

def box12134_6_gram4 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box12134_6_gram5 box12134_6_gram8
private theorem box12134_6_gram4_checked : box12134_6_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram4_run box12134_6_gram4_left_eq box12134_6_gram4_right_eq box12134_6_gram5_checked box12134_6_gram8_checked

private theorem box12134_6_gram11_run : box12134_6_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram3_right

private def box12134_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram3_right 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box12134_6_gram11_left : Option (Grid 12) := box12134_6_gram11_leftRows.map Grid.ofRows
private theorem box12134_6_gram11_left_eq : splitChild? row12134Orientation.signs box12134_6_gram3_right 0 0 3 10 (-159796477886777) false = box12134_6_gram11_left := by decide +kernel

private def box12134_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram3_right 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box12134_6_gram11_right : Option (Grid 12) := box12134_6_gram11_rightRows.map Grid.ofRows
private theorem box12134_6_gram11_right_eq : splitChild? row12134Orientation.signs box12134_6_gram3_right 0 0 3 10 (-159796477886777) true = box12134_6_gram11_right := by decide +kernel

private def box12134_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram11_left.bind (run row12134Orientation.signs 16 0xb1a7b794b194719491749183b4a98174978381738743849343a787a3a873a173))).map Grid.toRows)
private def box12134_6_gram12_run0 : Option (Grid 12) := box12134_6_gram12_run0Rows.map Grid.ofRows
private theorem box12134_6_gram12_run0_eq : (box12134_6_gram11_left.bind (run row12134Orientation.signs 16 0xb1a7b794b194719491749183b4a98174978381738743849343a787a3a873a173)) = box12134_6_gram12_run0 := by decide +kernel

private theorem box12134_6_gram12_run : box12134_6_gram11_left.bind (run row12134Orientation.signs 16 0xb1a7b794b194719491749183b4a98174978381738743849343a787a3a873a173) = box12134_6_gram12_run0 :=
  box12134_6_gram12_run0_eq

def box12134_6_gram12 : Tree 12 := .close 16 0xb1a7b794b194719491749183b4a98174978381738743849343a787a3a873a173
private theorem box12134_6_gram12_checked : box12134_6_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram12_run (by decide +kernel)

private def box12134_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram11_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_6_gram13_run0 : Option (Grid 12) := box12134_6_gram13_run0Rows.map Grid.ofRows
private theorem box12134_6_gram13_run0_eq : (box12134_6_gram11_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_6_gram13_run0 := by decide +kernel

private theorem box12134_6_gram13_run : box12134_6_gram11_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_6_gram13_run0 :=
  box12134_6_gram13_run0_eq

private def box12134_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram13_run0 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram13_left : Option (Grid 12) := box12134_6_gram13_leftRows.map Grid.ofRows
private theorem box12134_6_gram13_left_eq : splitChild? row12134Orientation.signs box12134_6_gram13_run0 0 0 9 10 (66641564686244) false = box12134_6_gram13_left := by decide +kernel

private def box12134_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram13_run0 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram13_right : Option (Grid 12) := box12134_6_gram13_rightRows.map Grid.ofRows
private theorem box12134_6_gram13_right_eq : splitChild? row12134Orientation.signs box12134_6_gram13_run0 0 0 9 10 (66641564686244) true = box12134_6_gram13_right := by decide +kernel

private def box12134_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram13_left.bind (run row12134Orientation.signs 5 0xa39797a3a973a39797a4))).map Grid.toRows)
private def box12134_6_gram14_run0 : Option (Grid 12) := box12134_6_gram14_run0Rows.map Grid.ofRows
private theorem box12134_6_gram14_run0_eq : (box12134_6_gram13_left.bind (run row12134Orientation.signs 5 0xa39797a3a973a39797a4)) = box12134_6_gram14_run0 := by decide +kernel

private theorem box12134_6_gram14_run : box12134_6_gram13_left.bind (run row12134Orientation.signs 5 0xa39797a3a973a39797a4) = box12134_6_gram14_run0 :=
  box12134_6_gram14_run0_eq

def box12134_6_gram14 : Tree 12 := .close 5 0xa39797a3a973a39797a4
private theorem box12134_6_gram14_checked : box12134_6_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram14_run (by decide +kernel)

private def box12134_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram13_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram15_run0 : Option (Grid 12) := box12134_6_gram15_run0Rows.map Grid.ofRows
private theorem box12134_6_gram15_run0_eq : (box12134_6_gram13_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram15_run0 := by decide +kernel

private theorem box12134_6_gram15_run : box12134_6_gram13_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram15_run0 :=
  box12134_6_gram15_run0_eq

private def box12134_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram15_run0 0 0 3 9 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram15_left : Option (Grid 12) := box12134_6_gram15_leftRows.map Grid.ofRows
private theorem box12134_6_gram15_left_eq : splitChild? row12134Orientation.signs box12134_6_gram15_run0 0 0 3 9 (89930292986377) false = box12134_6_gram15_left := by decide +kernel

private def box12134_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram15_run0 0 0 3 9 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram15_right : Option (Grid 12) := box12134_6_gram15_rightRows.map Grid.ofRows
private theorem box12134_6_gram15_right_eq : splitChild? row12134Orientation.signs box12134_6_gram15_run0 0 0 3 9 (89930292986377) true = box12134_6_gram15_right := by decide +kernel

private def box12134_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram15_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_6_gram16_run0 : Option (Grid 12) := box12134_6_gram16_run0Rows.map Grid.ofRows
private theorem box12134_6_gram16_run0_eq : (box12134_6_gram15_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_6_gram16_run0 := by decide +kernel

private theorem box12134_6_gram16_run : box12134_6_gram15_left.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_6_gram16_run0 :=
  box12134_6_gram16_run0_eq

def box12134_6_gram16 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_6_gram16_checked : box12134_6_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram16_run (by decide +kernel)

private def box12134_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram15_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893))).map Grid.toRows)
private def box12134_6_gram17_run0 : Option (Grid 12) := box12134_6_gram17_run0Rows.map Grid.ofRows
private theorem box12134_6_gram17_run0_eq : (box12134_6_gram15_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893)) = box12134_6_gram17_run0 := by decide +kernel

private theorem box12134_6_gram17_run : box12134_6_gram15_right.bind (run row12134Orientation.signs 5 0x97bab794978387a3a893) = box12134_6_gram17_run0 :=
  box12134_6_gram17_run0_eq

private def box12134_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram17_run0 0 0 3 10 (-136507749586644) false).map Grid.toRows)
private def box12134_6_gram17_left : Option (Grid 12) := box12134_6_gram17_leftRows.map Grid.ofRows
private theorem box12134_6_gram17_left_eq : splitChild? row12134Orientation.signs box12134_6_gram17_run0 0 0 3 10 (-136507749586644) false = box12134_6_gram17_left := by decide +kernel

private def box12134_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram17_run0 0 0 3 10 (-136507749586644) true).map Grid.toRows)
private def box12134_6_gram17_right : Option (Grid 12) := box12134_6_gram17_rightRows.map Grid.ofRows
private theorem box12134_6_gram17_right_eq : splitChild? row12134Orientation.signs box12134_6_gram17_run0 0 0 3 10 (-136507749586644) true = box12134_6_gram17_right := by decide +kernel

private def box12134_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram17_left.bind (run row12134Orientation.signs 8 0x7194917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_6_gram18_run0 : Option (Grid 12) := box12134_6_gram18_run0Rows.map Grid.ofRows
private theorem box12134_6_gram18_run0_eq : (box12134_6_gram17_left.bind (run row12134Orientation.signs 8 0x7194917497a397839183817387a3a893)) = box12134_6_gram18_run0 := by decide +kernel

private theorem box12134_6_gram18_run : box12134_6_gram17_left.bind (run row12134Orientation.signs 8 0x7194917497a397839183817387a3a893) = box12134_6_gram18_run0 :=
  box12134_6_gram18_run0_eq

def box12134_6_gram18 : Tree 12 := .close 8 0x7194917497a397839183817387a3a893
private theorem box12134_6_gram18_checked : box12134_6_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram18_run (by decide +kernel)

private def box12134_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram17_right.bind (run row12134Orientation.signs 6 0x304143b9b3a7b794978387a3))).map Grid.toRows)
private def box12134_6_gram19_run0 : Option (Grid 12) := box12134_6_gram19_run0Rows.map Grid.ofRows
private theorem box12134_6_gram19_run0_eq : (box12134_6_gram17_right.bind (run row12134Orientation.signs 6 0x304143b9b3a7b794978387a3)) = box12134_6_gram19_run0 := by decide +kernel

private theorem box12134_6_gram19_run : box12134_6_gram17_right.bind (run row12134Orientation.signs 6 0x304143b9b3a7b794978387a3) = box12134_6_gram19_run0 :=
  box12134_6_gram19_run0_eq

def box12134_6_gram19 : Tree 12 := .close 6 0x304143b9b3a7b794978387a3
private theorem box12134_6_gram19_checked : box12134_6_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram19_run (by decide +kernel)

def box12134_6_gram17 : Tree 12 := .split 5 0x97bab794978387a3a893 3 10 (-136507749586644) box12134_6_gram18 box12134_6_gram19
private theorem box12134_6_gram17_checked : box12134_6_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram17_run box12134_6_gram17_left_eq box12134_6_gram17_right_eq box12134_6_gram18_checked box12134_6_gram19_checked

def box12134_6_gram15 : Tree 12 := .split 1 0xb4a9 3 9 (89930292986377) box12134_6_gram16 box12134_6_gram17
private theorem box12134_6_gram15_checked : box12134_6_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram15_run box12134_6_gram15_left_eq box12134_6_gram15_right_eq box12134_6_gram16_checked box12134_6_gram17_checked

def box12134_6_gram13 : Tree 12 := .split 2 0x978387a3 9 10 (66641564686244) box12134_6_gram14 box12134_6_gram15
private theorem box12134_6_gram13_checked : box12134_6_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram13_run box12134_6_gram13_left_eq box12134_6_gram13_right_eq box12134_6_gram14_checked box12134_6_gram15_checked

def box12134_6_gram11 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box12134_6_gram12 box12134_6_gram13
private theorem box12134_6_gram11_checked : box12134_6_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram11_run box12134_6_gram11_left_eq box12134_6_gram11_right_eq box12134_6_gram12_checked box12134_6_gram13_checked

def box12134_6_gram3 : Tree 12 := .split 1 0x97a4 3 9 (66641564686244) box12134_6_gram4 box12134_6_gram11
private theorem box12134_6_gram3_checked : box12134_6_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram3_run box12134_6_gram3_left_eq box12134_6_gram3_right_eq box12134_6_gram4_checked box12134_6_gram11_checked

private def box12134_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_6_gram20_run0 : Option (Grid 12) := box12134_6_gram20_run0Rows.map Grid.ofRows
private theorem box12134_6_gram20_run0_eq : (box12134_6_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_6_gram20_run0 := by decide +kernel

private theorem box12134_6_gram20_run : box12134_6_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_6_gram20_run0 :=
  box12134_6_gram20_run0_eq

private def box12134_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram20_run0 0 0 9 10 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram20_left : Option (Grid 12) := box12134_6_gram20_leftRows.map Grid.ofRows
private theorem box12134_6_gram20_left_eq : splitChild? row12134Orientation.signs box12134_6_gram20_run0 0 0 9 10 (159796477886776) false = box12134_6_gram20_left := by decide +kernel

private def box12134_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram20_run0 0 0 9 10 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram20_right : Option (Grid 12) := box12134_6_gram20_rightRows.map Grid.ofRows
private theorem box12134_6_gram20_right_eq : splitChild? row12134Orientation.signs box12134_6_gram20_run0 0 0 9 10 (159796477886776) true = box12134_6_gram20_right := by decide +kernel

private def box12134_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram20_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_6_gram21_run0 : Option (Grid 12) := box12134_6_gram21_run0Rows.map Grid.ofRows
private theorem box12134_6_gram21_run0_eq : (box12134_6_gram20_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_6_gram21_run0 := by decide +kernel

private theorem box12134_6_gram21_run : box12134_6_gram20_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_6_gram21_run0 :=
  box12134_6_gram21_run0_eq

private def box12134_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram21_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram21_left : Option (Grid 12) := box12134_6_gram21_leftRows.map Grid.ofRows
private theorem box12134_6_gram21_left_eq : splitChild? row12134Orientation.signs box12134_6_gram21_run0 0 0 3 9 (66641564686244) false = box12134_6_gram21_left := by decide +kernel

private def box12134_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram21_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram21_right : Option (Grid 12) := box12134_6_gram21_rightRows.map Grid.ofRows
private theorem box12134_6_gram21_right_eq : splitChild? row12134Orientation.signs box12134_6_gram21_run0 0 0 3 9 (66641564686244) true = box12134_6_gram21_right := by decide +kernel

private def box12134_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram21_left.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_6_gram22_run0 : Option (Grid 12) := box12134_6_gram22_run0Rows.map Grid.ofRows
private theorem box12134_6_gram22_run0_eq : (box12134_6_gram21_left.bind (run row12134Orientation.signs 1 0xa394)) = box12134_6_gram22_run0 := by decide +kernel

private theorem box12134_6_gram22_run : box12134_6_gram21_left.bind (run row12134Orientation.signs 1 0xa394) = box12134_6_gram22_run0 :=
  box12134_6_gram22_run0_eq

private def box12134_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram22_run0 0 0 3 10 (-152927586224803) false).map Grid.toRows)
private def box12134_6_gram22_left : Option (Grid 12) := box12134_6_gram22_leftRows.map Grid.ofRows
private theorem box12134_6_gram22_left_eq : splitChild? row12134Orientation.signs box12134_6_gram22_run0 0 0 3 10 (-152927586224803) false = box12134_6_gram22_left := by decide +kernel

private def box12134_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram22_run0 0 0 3 10 (-152927586224803) true).map Grid.toRows)
private def box12134_6_gram22_right : Option (Grid 12) := box12134_6_gram22_rightRows.map Grid.ofRows
private theorem box12134_6_gram22_right_eq : splitChild? row12134Orientation.signs box12134_6_gram22_run0 0 0 3 10 (-152927586224803) true = box12134_6_gram22_right := by decide +kernel

private def box12134_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram22_left.bind (run row12134Orientation.signs 7 0xa073978343a787a3a893a873a173))).map Grid.toRows)
private def box12134_6_gram23_run0 : Option (Grid 12) := box12134_6_gram23_run0Rows.map Grid.ofRows
private theorem box12134_6_gram23_run0_eq : (box12134_6_gram22_left.bind (run row12134Orientation.signs 7 0xa073978343a787a3a893a873a173)) = box12134_6_gram23_run0 := by decide +kernel

private theorem box12134_6_gram23_run : box12134_6_gram22_left.bind (run row12134Orientation.signs 7 0xa073978343a787a3a893a873a173) = box12134_6_gram23_run0 :=
  box12134_6_gram23_run0_eq

private def box12134_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram23_run0 0 0 3 9 (43352836386111) false).map Grid.toRows)
private def box12134_6_gram23_left : Option (Grid 12) := box12134_6_gram23_leftRows.map Grid.ofRows
private theorem box12134_6_gram23_left_eq : splitChild? row12134Orientation.signs box12134_6_gram23_run0 0 0 3 9 (43352836386111) false = box12134_6_gram23_left := by decide +kernel

private def box12134_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram23_run0 0 0 3 9 (43352836386111) true).map Grid.toRows)
private def box12134_6_gram23_right : Option (Grid 12) := box12134_6_gram23_rightRows.map Grid.ofRows
private theorem box12134_6_gram23_right_eq : splitChild? row12134Orientation.signs box12134_6_gram23_run0 0 0 3 9 (43352836386111) true = box12134_6_gram23_right := by decide +kernel

private def box12134_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram23_left.bind (run row12134Orientation.signs 18 0x307474934093907397437043403143ba70a8b3a7a894b394a39487a3a8938493a0939083))).map Grid.toRows)
private def box12134_6_gram24_run0 : Option (Grid 12) := box12134_6_gram24_run0Rows.map Grid.ofRows
private theorem box12134_6_gram24_run0_eq : (box12134_6_gram23_left.bind (run row12134Orientation.signs 18 0x307474934093907397437043403143ba70a8b3a7a894b394a39487a3a8938493a0939083)) = box12134_6_gram24_run0 := by decide +kernel

private theorem box12134_6_gram24_run : box12134_6_gram23_left.bind (run row12134Orientation.signs 18 0x307474934093907397437043403143ba70a8b3a7a894b394a39487a3a8938493a0939083) = box12134_6_gram24_run0 :=
  box12134_6_gram24_run0_eq

def box12134_6_gram24 : Tree 12 := .close 18 0x307474934093907397437043403143ba70a8b3a7a894b394a39487a3a8938493a0939083
private theorem box12134_6_gram24_checked : box12134_6_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram24_run (by decide +kernel)

private def box12134_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram23_right.bind (run row12134Orientation.signs 7 0xa197a19471949174974191a79743))).map Grid.toRows)
private def box12134_6_gram25_run0 : Option (Grid 12) := box12134_6_gram25_run0Rows.map Grid.ofRows
private theorem box12134_6_gram25_run0_eq : (box12134_6_gram23_right.bind (run row12134Orientation.signs 7 0xa197a19471949174974191a79743)) = box12134_6_gram25_run0 := by decide +kernel

private theorem box12134_6_gram25_run : box12134_6_gram23_right.bind (run row12134Orientation.signs 7 0xa197a19471949174974191a79743) = box12134_6_gram25_run0 :=
  box12134_6_gram25_run0_eq

def box12134_6_gram25 : Tree 12 := .close 7 0xa197a19471949174974191a79743
private theorem box12134_6_gram25_checked : box12134_6_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram25_run (by decide +kernel)

def box12134_6_gram23 : Tree 12 := .split 7 0xa073978343a787a3a893a873a173 3 9 (43352836386111) box12134_6_gram24 box12134_6_gram25
private theorem box12134_6_gram23_checked : box12134_6_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram23_run box12134_6_gram23_left_eq box12134_6_gram23_right_eq box12134_6_gram24_checked box12134_6_gram25_checked

private def box12134_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram22_right.bind (run row12134Orientation.signs 6 0x43bab39443bab394a073b3a7))).map Grid.toRows)
private def box12134_6_gram26_run0 : Option (Grid 12) := box12134_6_gram26_run0Rows.map Grid.ofRows
private theorem box12134_6_gram26_run0_eq : (box12134_6_gram22_right.bind (run row12134Orientation.signs 6 0x43bab39443bab394a073b3a7)) = box12134_6_gram26_run0 := by decide +kernel

private theorem box12134_6_gram26_run : box12134_6_gram22_right.bind (run row12134Orientation.signs 6 0x43bab39443bab394a073b3a7) = box12134_6_gram26_run0 :=
  box12134_6_gram26_run0_eq

private def box12134_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram26_run0 0 0 3 9 (43352836386111) false).map Grid.toRows)
private def box12134_6_gram26_left : Option (Grid 12) := box12134_6_gram26_leftRows.map Grid.ofRows
private theorem box12134_6_gram26_left_eq : splitChild? row12134Orientation.signs box12134_6_gram26_run0 0 0 3 9 (43352836386111) false = box12134_6_gram26_left := by decide +kernel

private def box12134_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram26_run0 0 0 3 9 (43352836386111) true).map Grid.toRows)
private def box12134_6_gram26_right : Option (Grid 12) := box12134_6_gram26_rightRows.map Grid.ofRows
private theorem box12134_6_gram26_right_eq : splitChild? row12134Orientation.signs box12134_6_gram26_run0 0 0 3 9 (43352836386111) true = box12134_6_gram26_right := by decide +kernel

private def box12134_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram26_left.bind (run row12134Orientation.signs 12 0xa073a0437043403143ba43b970a8b39487a3a893a0939083))).map Grid.toRows)
private def box12134_6_gram27_run0 : Option (Grid 12) := box12134_6_gram27_run0Rows.map Grid.ofRows
private theorem box12134_6_gram27_run0_eq : (box12134_6_gram26_left.bind (run row12134Orientation.signs 12 0xa073a0437043403143ba43b970a8b39487a3a893a0939083)) = box12134_6_gram27_run0 := by decide +kernel

private theorem box12134_6_gram27_run : box12134_6_gram26_left.bind (run row12134Orientation.signs 12 0xa073a0437043403143ba43b970a8b39487a3a893a0939083) = box12134_6_gram27_run0 :=
  box12134_6_gram27_run0_eq

def box12134_6_gram27 : Tree 12 := .close 12 0xa073a0437043403143ba43b970a8b39487a3a893a0939083
private theorem box12134_6_gram27_checked : box12134_6_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram27_run (by decide +kernel)

private def box12134_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram26_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_6_gram28_run0 : Option (Grid 12) := box12134_6_gram28_run0Rows.map Grid.ofRows
private theorem box12134_6_gram28_run0_eq : (box12134_6_gram26_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_6_gram28_run0 := by decide +kernel

private theorem box12134_6_gram28_run : box12134_6_gram26_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_6_gram28_run0 :=
  box12134_6_gram28_run0_eq

private def box12134_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram28_run0 0 0 9 10 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram28_left : Option (Grid 12) := box12134_6_gram28_leftRows.map Grid.ofRows
private theorem box12134_6_gram28_left_eq : splitChild? row12134Orientation.signs box12134_6_gram28_run0 0 0 9 10 (136507749586643) false = box12134_6_gram28_left := by decide +kernel

private def box12134_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram28_run0 0 0 9 10 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram28_right : Option (Grid 12) := box12134_6_gram28_rightRows.map Grid.ofRows
private theorem box12134_6_gram28_right_eq : splitChild? row12134Orientation.signs box12134_6_gram28_run0 0 0 9 10 (136507749586643) true = box12134_6_gram28_right := by decide +kernel

private def box12134_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram28_left.bind (run row12134Orientation.signs 5 0x43b9b4a943a9a39797a3))).map Grid.toRows)
private def box12134_6_gram29_run0 : Option (Grid 12) := box12134_6_gram29_run0Rows.map Grid.ofRows
private theorem box12134_6_gram29_run0_eq : (box12134_6_gram28_left.bind (run row12134Orientation.signs 5 0x43b9b4a943a9a39797a3)) = box12134_6_gram29_run0 := by decide +kernel

private theorem box12134_6_gram29_run : box12134_6_gram28_left.bind (run row12134Orientation.signs 5 0x43b9b4a943a9a39797a3) = box12134_6_gram29_run0 :=
  box12134_6_gram29_run0_eq

def box12134_6_gram29 : Tree 12 := .close 5 0x43b9b4a943a9a39797a3
private theorem box12134_6_gram29_checked : box12134_6_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram29_run (by decide +kernel)

private def box12134_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram28_right.bind (run row12134Orientation.signs 6 0xb3a7b794b394b49343bab4a9))).map Grid.toRows)
private def box12134_6_gram30_run0 : Option (Grid 12) := box12134_6_gram30_run0Rows.map Grid.ofRows
private theorem box12134_6_gram30_run0_eq : (box12134_6_gram28_right.bind (run row12134Orientation.signs 6 0xb3a7b794b394b49343bab4a9)) = box12134_6_gram30_run0 := by decide +kernel

private theorem box12134_6_gram30_run : box12134_6_gram28_right.bind (run row12134Orientation.signs 6 0xb3a7b794b394b49343bab4a9) = box12134_6_gram30_run0 :=
  box12134_6_gram30_run0_eq

def box12134_6_gram30 : Tree 12 := .close 6 0xb3a7b794b394b49343bab4a9
private theorem box12134_6_gram30_checked : box12134_6_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram30_run (by decide +kernel)

def box12134_6_gram28 : Tree 12 := .split 3 0x978387a3a893 9 10 (136507749586643) box12134_6_gram29 box12134_6_gram30
private theorem box12134_6_gram28_checked : box12134_6_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram28_run box12134_6_gram28_left_eq box12134_6_gram28_right_eq box12134_6_gram29_checked box12134_6_gram30_checked

def box12134_6_gram26 : Tree 12 := .split 6 0x43bab39443bab394a073b3a7 3 9 (43352836386111) box12134_6_gram27 box12134_6_gram28
private theorem box12134_6_gram26_checked : box12134_6_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram26_run box12134_6_gram26_left_eq box12134_6_gram26_right_eq box12134_6_gram27_checked box12134_6_gram28_checked

def box12134_6_gram22 : Tree 12 := .split 1 0xa394 3 10 (-152927586224803) box12134_6_gram23 box12134_6_gram26
private theorem box12134_6_gram22_checked : box12134_6_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram22_run box12134_6_gram22_left_eq box12134_6_gram22_right_eq box12134_6_gram23_checked box12134_6_gram26_checked

private theorem box12134_6_gram31_run : box12134_6_gram21_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram21_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram21_right

private def box12134_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram21_right 0 0 3 10 (-157249840474558) false).map Grid.toRows)
private def box12134_6_gram31_left : Option (Grid 12) := box12134_6_gram31_leftRows.map Grid.ofRows
private theorem box12134_6_gram31_left_eq : splitChild? row12134Orientation.signs box12134_6_gram21_right 0 0 3 10 (-157249840474558) false = box12134_6_gram31_left := by decide +kernel

private def box12134_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram21_right 0 0 3 10 (-157249840474558) true).map Grid.toRows)
private def box12134_6_gram31_right : Option (Grid 12) := box12134_6_gram31_rightRows.map Grid.ofRows
private theorem box12134_6_gram31_right_eq : splitChild? row12134Orientation.signs box12134_6_gram21_right 0 0 3 10 (-157249840474558) true = box12134_6_gram31_right := by decide +kernel

private def box12134_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram31_left.bind (run row12134Orientation.signs 22 0x704140314370743043107194917491834073974370434087708481749783817387438493403143a787a3a873))).map Grid.toRows)
private def box12134_6_gram32_run0 : Option (Grid 12) := box12134_6_gram32_run0Rows.map Grid.ofRows
private theorem box12134_6_gram32_run0_eq : (box12134_6_gram31_left.bind (run row12134Orientation.signs 22 0x704140314370743043107194917491834073974370434087708481749783817387438493403143a787a3a873)) = box12134_6_gram32_run0 := by decide +kernel

private theorem box12134_6_gram32_run : box12134_6_gram31_left.bind (run row12134Orientation.signs 22 0x704140314370743043107194917491834073974370434087708481749783817387438493403143a787a3a873) = box12134_6_gram32_run0 :=
  box12134_6_gram32_run0_eq

def box12134_6_gram32 : Tree 12 := .close 22 0x704140314370743043107194917491834073974370434087708481749783817387438493403143a787a3a873
private theorem box12134_6_gram32_checked : box12134_6_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram32_run (by decide +kernel)

private def box12134_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram31_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_6_gram33_run0 : Option (Grid 12) := box12134_6_gram33_run0Rows.map Grid.ofRows
private theorem box12134_6_gram33_run0_eq : (box12134_6_gram31_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_6_gram33_run0 := by decide +kernel

private theorem box12134_6_gram33_run : box12134_6_gram31_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_6_gram33_run0 :=
  box12134_6_gram33_run0_eq

private def box12134_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram33_run0 0 0 3 9 (89930292986377) false).map Grid.toRows)
private def box12134_6_gram33_left : Option (Grid 12) := box12134_6_gram33_leftRows.map Grid.ofRows
private theorem box12134_6_gram33_left_eq : splitChild? row12134Orientation.signs box12134_6_gram33_run0 0 0 3 9 (89930292986377) false = box12134_6_gram33_left := by decide +kernel

private def box12134_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram33_run0 0 0 3 9 (89930292986377) true).map Grid.toRows)
private def box12134_6_gram33_right : Option (Grid 12) := box12134_6_gram33_rightRows.map Grid.ofRows
private theorem box12134_6_gram33_right_eq : splitChild? row12134Orientation.signs box12134_6_gram33_run0 0 0 3 9 (89930292986377) true = box12134_6_gram33_right := by decide +kernel

private def box12134_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram33_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_6_gram34_run0 : Option (Grid 12) := box12134_6_gram34_run0Rows.map Grid.ofRows
private theorem box12134_6_gram34_run0_eq : (box12134_6_gram33_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_6_gram34_run0 := by decide +kernel

private theorem box12134_6_gram34_run : box12134_6_gram33_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_6_gram34_run0 :=
  box12134_6_gram34_run0_eq

private def box12134_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram34_run0 0 0 9 10 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram34_left : Option (Grid 12) := box12134_6_gram34_leftRows.map Grid.ofRows
private theorem box12134_6_gram34_left_eq : splitChild? row12134Orientation.signs box12134_6_gram34_run0 0 0 9 10 (136507749586643) false = box12134_6_gram34_left := by decide +kernel

private def box12134_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram34_run0 0 0 9 10 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram34_right : Option (Grid 12) := box12134_6_gram34_rightRows.map Grid.ofRows
private theorem box12134_6_gram34_right_eq : splitChild? row12134Orientation.signs box12134_6_gram34_run0 0 0 9 10 (136507749586643) true = box12134_6_gram34_right := by decide +kernel

private def box12134_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram34_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9))).map Grid.toRows)
private def box12134_6_gram35_run0 : Option (Grid 12) := box12134_6_gram35_run0Rows.map Grid.ofRows
private theorem box12134_6_gram35_run0_eq : (box12134_6_gram34_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9)) = box12134_6_gram35_run0 := by decide +kernel

private theorem box12134_6_gram35_run : box12134_6_gram34_left.bind (run row12134Orientation.signs 6 0xb3a9b3a7b794b39443bab4a9) = box12134_6_gram35_run0 :=
  box12134_6_gram35_run0_eq

def box12134_6_gram35 : Tree 12 := .close 6 0xb3a9b3a7b794b39443bab4a9
private theorem box12134_6_gram35_checked : box12134_6_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram35_run (by decide +kernel)

private def box12134_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram34_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893))).map Grid.toRows)
private def box12134_6_gram36_run0 : Option (Grid 12) := box12134_6_gram36_run0Rows.map Grid.ofRows
private theorem box12134_6_gram36_run0_eq : (box12134_6_gram34_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893)) = box12134_6_gram36_run0 := by decide +kernel

private theorem box12134_6_gram36_run : box12134_6_gram34_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893) = box12134_6_gram36_run0 :=
  box12134_6_gram36_run0_eq

def box12134_6_gram36 : Tree 12 := .close 8 0x43b9b3a7b794b3949783b4a987a3a893
private theorem box12134_6_gram36_checked : box12134_6_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram36_run (by decide +kernel)

def box12134_6_gram34 : Tree 12 := .split 3 0x978387a3a893 9 10 (136507749586643) box12134_6_gram35 box12134_6_gram36
private theorem box12134_6_gram34_checked : box12134_6_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram34_run box12134_6_gram34_left_eq box12134_6_gram34_right_eq box12134_6_gram35_checked box12134_6_gram36_checked

private def box12134_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram33_right.bind (run row12134Orientation.signs 19 0x87a3a8738741817387a38493a873874143bab394849343bab394817343bab39487a3a8938193))).map Grid.toRows)
private def box12134_6_gram37_run0 : Option (Grid 12) := box12134_6_gram37_run0Rows.map Grid.ofRows
private theorem box12134_6_gram37_run0_eq : (box12134_6_gram33_right.bind (run row12134Orientation.signs 19 0x87a3a8738741817387a38493a873874143bab394849343bab394817343bab39487a3a8938193)) = box12134_6_gram37_run0 := by decide +kernel

private theorem box12134_6_gram37_run : box12134_6_gram33_right.bind (run row12134Orientation.signs 19 0x87a3a8738741817387a38493a873874143bab394849343bab394817343bab39487a3a8938193) = box12134_6_gram37_run0 :=
  box12134_6_gram37_run0_eq

private def box12134_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram37_run0 0 0 9 10 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram37_left : Option (Grid 12) := box12134_6_gram37_leftRows.map Grid.ofRows
private theorem box12134_6_gram37_left_eq : splitChild? row12134Orientation.signs box12134_6_gram37_run0 0 0 9 10 (136507749586643) false = box12134_6_gram37_left := by decide +kernel

private def box12134_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram37_run0 0 0 9 10 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram37_right : Option (Grid 12) := box12134_6_gram37_rightRows.map Grid.ofRows
private theorem box12134_6_gram37_right_eq : splitChild? row12134Orientation.signs box12134_6_gram37_run0 0 0 9 10 (136507749586643) true = box12134_6_gram37_right := by decide +kernel

private def box12134_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram37_left.bind (run row12134Orientation.signs 7 0x91a7a1949174978397ba91838173))).map Grid.toRows)
private def box12134_6_gram38_run0 : Option (Grid 12) := box12134_6_gram38_run0Rows.map Grid.ofRows
private theorem box12134_6_gram38_run0_eq : (box12134_6_gram37_left.bind (run row12134Orientation.signs 7 0x91a7a1949174978397ba91838173)) = box12134_6_gram38_run0 := by decide +kernel

private theorem box12134_6_gram38_run : box12134_6_gram37_left.bind (run row12134Orientation.signs 7 0x91a7a1949174978397ba91838173) = box12134_6_gram38_run0 :=
  box12134_6_gram38_run0_eq

def box12134_6_gram38 : Tree 12 := .close 7 0x91a7a1949174978397ba91838173
private theorem box12134_6_gram38_checked : box12134_6_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram38_run (by decide +kernel)

private def box12134_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram37_right.bind (run row12134Orientation.signs 9 0x91a7a194917497839183817391a487a3a893))).map Grid.toRows)
private def box12134_6_gram39_run0 : Option (Grid 12) := box12134_6_gram39_run0Rows.map Grid.ofRows
private theorem box12134_6_gram39_run0_eq : (box12134_6_gram37_right.bind (run row12134Orientation.signs 9 0x91a7a194917497839183817391a487a3a893)) = box12134_6_gram39_run0 := by decide +kernel

private theorem box12134_6_gram39_run : box12134_6_gram37_right.bind (run row12134Orientation.signs 9 0x91a7a194917497839183817391a487a3a893) = box12134_6_gram39_run0 :=
  box12134_6_gram39_run0_eq

def box12134_6_gram39 : Tree 12 := .close 9 0x91a7a194917497839183817391a487a3a893
private theorem box12134_6_gram39_checked : box12134_6_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram39_run (by decide +kernel)

def box12134_6_gram37 : Tree 12 := .split 19 0x87a3a8738741817387a38493a873874143bab394849343bab394817343bab39487a3a8938193 9 10 (136507749586643) box12134_6_gram38 box12134_6_gram39
private theorem box12134_6_gram37_checked : box12134_6_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram37_run box12134_6_gram37_left_eq box12134_6_gram37_right_eq box12134_6_gram38_checked box12134_6_gram39_checked

def box12134_6_gram33 : Tree 12 := .split 1 0xb3a7 3 9 (89930292986377) box12134_6_gram34 box12134_6_gram37
private theorem box12134_6_gram33_checked : box12134_6_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram33_run box12134_6_gram33_left_eq box12134_6_gram33_right_eq box12134_6_gram34_checked box12134_6_gram37_checked

def box12134_6_gram31 : Tree 12 := .split 0 0x0 3 10 (-157249840474558) box12134_6_gram32 box12134_6_gram33
private theorem box12134_6_gram31_checked : box12134_6_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram31_run box12134_6_gram31_left_eq box12134_6_gram31_right_eq box12134_6_gram32_checked box12134_6_gram33_checked

def box12134_6_gram21 : Tree 12 := .split 2 0x97bab4a9 3 9 (66641564686244) box12134_6_gram22 box12134_6_gram31
private theorem box12134_6_gram21_checked : box12134_6_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram21_run box12134_6_gram21_left_eq box12134_6_gram21_right_eq box12134_6_gram22_checked box12134_6_gram31_checked

private def box12134_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram20_right.bind (run row12134Orientation.signs 11 0x917497ba97a5a895b76575b495ba54ba54b9b4a991a4))).map Grid.toRows)
private def box12134_6_gram40_run0 : Option (Grid 12) := box12134_6_gram40_run0Rows.map Grid.ofRows
private theorem box12134_6_gram40_run0_eq : (box12134_6_gram20_right.bind (run row12134Orientation.signs 11 0x917497ba97a5a895b76575b495ba54ba54b9b4a991a4)) = box12134_6_gram40_run0 := by decide +kernel

private theorem box12134_6_gram40_run : box12134_6_gram20_right.bind (run row12134Orientation.signs 11 0x917497ba97a5a895b76575b495ba54ba54b9b4a991a4) = box12134_6_gram40_run0 :=
  box12134_6_gram40_run0_eq

private def box12134_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram40_run0 0 0 3 9 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram40_left : Option (Grid 12) := box12134_6_gram40_leftRows.map Grid.ofRows
private theorem box12134_6_gram40_left_eq : splitChild? row12134Orientation.signs box12134_6_gram40_run0 0 0 3 9 (66641564686244) false = box12134_6_gram40_left := by decide +kernel

private def box12134_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram40_run0 0 0 3 9 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram40_right : Option (Grid 12) := box12134_6_gram40_rightRows.map Grid.ofRows
private theorem box12134_6_gram40_right_eq : splitChild? row12134Orientation.signs box12134_6_gram40_run0 0 0 3 9 (66641564686244) true = box12134_6_gram40_right := by decide +kernel

private def box12134_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram40_left.bind (run row12134Orientation.signs 32 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591923190319580b0a4917487a3a2935193a09392319031213097ba3295a085b76575b491749231213054b992b597a5a895b4953295518395809280539850989031))).map Grid.toRows)
private def box12134_6_gram41_run0 : Option (Grid 12) := box12134_6_gram41_run0Rows.map Grid.ofRows
private theorem box12134_6_gram41_run0_eq : (box12134_6_gram40_left.bind (run row12134Orientation.signs 32 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591923190319580b0a4917487a3a2935193a09392319031213097ba3295a085b76575b491749231213054b992b597a5a895b4953295518395809280539850989031)) = box12134_6_gram41_run0 := by decide +kernel

private def box12134_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram41_run0.bind (run row12134Orientation.signs 32 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591))).map Grid.toRows)
private def box12134_6_gram41_run32 : Option (Grid 12) := box12134_6_gram41_run32Rows.map Grid.ofRows
private theorem box12134_6_gram41_run32_eq : (box12134_6_gram41_run0.bind (run row12134Orientation.signs 32 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591)) = box12134_6_gram41_run32 := by decide +kernel

private def box12134_6_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram41_run32.bind (run row12134Orientation.signs 32 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031))).map Grid.toRows)
private def box12134_6_gram41_run64 : Option (Grid 12) := box12134_6_gram41_run64Rows.map Grid.ofRows
private theorem box12134_6_gram41_run64_eq : (box12134_6_gram41_run32.bind (run row12134Orientation.signs 32 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031)) = box12134_6_gram41_run64 := by decide +kernel

private def box12134_6_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram41_run64.bind (run row12134Orientation.signs 14 0x50b995a85098b076a895b0956095b75390319580a850965095a853a8))).map Grid.toRows)
private def box12134_6_gram41_run96 : Option (Grid 12) := box12134_6_gram41_run96Rows.map Grid.ofRows
private theorem box12134_6_gram41_run96_eq : (box12134_6_gram41_run64.bind (run row12134Orientation.signs 14 0x50b995a85098b076a895b0956095b75390319580a850965095a853a8)) = box12134_6_gram41_run96 := by decide +kernel

private theorem box12134_6_gram41_run : box12134_6_gram40_left.bind (run row12134Orientation.signs 110 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591923190319580b0a4917487a3a2935193a09392319031213097ba3295a085b76575b491749231213054b992b597a5a895b4953295518395809280539850989031) = box12134_6_gram41_run96 :=
  run_from_eq row12134Orientation.signs 32 78 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591923190319580b0a4917487a3a2935193a09392319031213097ba3295a085b76575b491749231213054b992b597a5a895b4953295518395809280539850989031 box12134_6_gram41_run0_eq (run_from_eq row12134Orientation.signs 32 46 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591 box12134_6_gram41_run32_eq (run_from_eq row12134Orientation.signs 32 14 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031 box12134_6_gram41_run64_eq (box12134_6_gram41_run96_eq)))

def box12134_6_gram41 : Tree 12 := .close 110 0x50b995a85098b076a895b0956095b75390319580a850965095a853a890a870a85098b3a7a387a087a895b395b765917487a3a093965260527591923190319580a850213097ba5098a38797a5a8953285b765917487a3a09375919031958097ba70a8b398a38797a5b895a8958295b765917475919031958097ba97a59174b75487a39031958097ba54b9a38797a5a895b495b7659174b05497a27591923190319580b0a4917487a3a2935193a09392319031213097ba3295a085b76575b491749231213054b992b597a5a895b4953295518395809280539850989031
private theorem box12134_6_gram41_checked : box12134_6_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram41_run (by decide +kernel)

private def box12134_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram40_right.bind (run row12134Orientation.signs 19 0x87a1a871874181a7a187a894a183847184ba81a7a89587a3a1839580a850a3948193a0939031))).map Grid.toRows)
private def box12134_6_gram42_run0 : Option (Grid 12) := box12134_6_gram42_run0Rows.map Grid.ofRows
private theorem box12134_6_gram42_run0_eq : (box12134_6_gram40_right.bind (run row12134Orientation.signs 19 0x87a1a871874181a7a187a894a183847184ba81a7a89587a3a1839580a850a3948193a0939031)) = box12134_6_gram42_run0 := by decide +kernel

private theorem box12134_6_gram42_run : box12134_6_gram40_right.bind (run row12134Orientation.signs 19 0x87a1a871874181a7a187a894a183847184ba81a7a89587a3a1839580a850a3948193a0939031) = box12134_6_gram42_run0 :=
  box12134_6_gram42_run0_eq

def box12134_6_gram42 : Tree 12 := .close 19 0x87a1a871874181a7a187a894a183847184ba81a7a89587a3a1839580a850a3948193a0939031
private theorem box12134_6_gram42_checked : box12134_6_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram42_run (by decide +kernel)

def box12134_6_gram40 : Tree 12 := .split 11 0x917497ba97a5a895b76575b495ba54ba54b9b4a991a4 3 9 (66641564686244) box12134_6_gram41 box12134_6_gram42
private theorem box12134_6_gram40_checked : box12134_6_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram40_run box12134_6_gram40_left_eq box12134_6_gram40_right_eq box12134_6_gram41_checked box12134_6_gram42_checked

def box12134_6_gram20 : Tree 12 := .split 1 0x91a4 9 10 (159796477886776) box12134_6_gram21 box12134_6_gram40
private theorem box12134_6_gram20_checked : box12134_6_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram20_run box12134_6_gram20_left_eq box12134_6_gram20_right_eq box12134_6_gram21_checked box12134_6_gram40_checked

def box12134_6_gram2 : Tree 12 := .split 3 0x403143a7a173 9 10 (113219021286510) box12134_6_gram3 box12134_6_gram20
theorem box12134_6_gram2_checked : box12134_6_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram2_run box12134_6_gram2_left_eq box12134_6_gram2_right_eq box12134_6_gram3_checked box12134_6_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
