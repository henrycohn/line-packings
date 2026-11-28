module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10.Bounds

/-! # Gram checks for row 12134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173))).map Grid.toRows)
private def box12134_10_gram2_run0 : Option (Grid 12) := box12134_10_gram2_run0Rows.map Grid.ofRows
private theorem box12134_10_gram2_run0_eq : (box12134_10_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173)) = box12134_10_gram2_run0 := by decide +kernel

private theorem box12134_10_gram2_run : box12134_10_gram1_left.bind (run row12134Orientation.signs 2 0x43a7a173) = box12134_10_gram2_run0 :=
  box12134_10_gram2_run0_eq

private def box12134_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram2_run0 0 0 9 10 (116128698489512) false).map Grid.toRows)
private def box12134_10_gram2_left : Option (Grid 12) := box12134_10_gram2_leftRows.map Grid.ofRows
private theorem box12134_10_gram2_left_eq : splitChild? row12134Orientation.signs box12134_10_gram2_run0 0 0 9 10 (116128698489512) false = box12134_10_gram2_left := by decide +kernel

private def box12134_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram2_run0 0 0 9 10 (116128698489512) true).map Grid.toRows)
private def box12134_10_gram2_right : Option (Grid 12) := box12134_10_gram2_rightRows.map Grid.ofRows
private theorem box12134_10_gram2_right_eq : splitChild? row12134Orientation.signs box12134_10_gram2_run0 0 0 9 10 (116128698489512) true = box12134_10_gram2_right := by decide +kernel

private def box12134_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_10_gram3_run0 : Option (Grid 12) := box12134_10_gram3_run0Rows.map Grid.ofRows
private theorem box12134_10_gram3_run0_eq : (box12134_10_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_10_gram3_run0 := by decide +kernel

private theorem box12134_10_gram3_run : box12134_10_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_10_gram3_run0 :=
  box12134_10_gram3_run0_eq

private def box12134_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram3_run0 0 0 3 9 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram3_left : Option (Grid 12) := box12134_10_gram3_leftRows.map Grid.ofRows
private theorem box12134_10_gram3_left_eq : splitChild? row12134Orientation.signs box12134_10_gram3_run0 0 0 3 9 (70267208676881) false = box12134_10_gram3_left := by decide +kernel

private def box12134_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram3_run0 0 0 3 9 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram3_right : Option (Grid 12) := box12134_10_gram3_rightRows.map Grid.ofRows
private theorem box12134_10_gram3_right_eq : splitChild? row12134Orientation.signs box12134_10_gram3_run0 0 0 3 9 (70267208676881) true = box12134_10_gram3_right := by decide +kernel

private theorem box12134_10_gram4_run : box12134_10_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram3_left

private def box12134_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram3_left 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box12134_10_gram4_left : Option (Grid 12) := box12134_10_gram4_leftRows.map Grid.ofRows
private theorem box12134_10_gram4_left_eq : splitChild? row12134Orientation.signs box12134_10_gram3_left 0 0 3 10 (-161990188302143) false = box12134_10_gram4_left := by decide +kernel

private def box12134_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram3_left 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box12134_10_gram4_right : Option (Grid 12) := box12134_10_gram4_rightRows.map Grid.ofRows
private theorem box12134_10_gram4_right_eq : splitChild? row12134Orientation.signs box12134_10_gram3_left 0 0 3 10 (-161990188302143) true = box12134_10_gram4_right := by decide +kernel

private def box12134_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram4_left.bind (run row12134Orientation.signs 26 0xa9747493a9739743974197ba91a7b7947194978397bab79487a39783a873a943b4a9a39487a3a893a873a943914343a791a4a173))).map Grid.toRows)
private def box12134_10_gram5_run0 : Option (Grid 12) := box12134_10_gram5_run0Rows.map Grid.ofRows
private theorem box12134_10_gram5_run0_eq : (box12134_10_gram4_left.bind (run row12134Orientation.signs 26 0xa9747493a9739743974197ba91a7b7947194978397bab79487a39783a873a943b4a9a39487a3a893a873a943914343a791a4a173)) = box12134_10_gram5_run0 := by decide +kernel

private theorem box12134_10_gram5_run : box12134_10_gram4_left.bind (run row12134Orientation.signs 26 0xa9747493a9739743974197ba91a7b7947194978397bab79487a39783a873a943b4a9a39487a3a893a873a943914343a791a4a173) = box12134_10_gram5_run0 :=
  box12134_10_gram5_run0_eq

def box12134_10_gram5 : Tree 12 := .close 26 0xa9747493a9739743974197ba91a7b7947194978397bab79487a39783a873a943b4a9a39487a3a893a873a943914343a791a4a173
private theorem box12134_10_gram5_checked : box12134_10_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram5_run (by decide +kernel)

private def box12134_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_10_gram6_run0 : Option (Grid 12) := box12134_10_gram6_run0Rows.map Grid.ofRows
private theorem box12134_10_gram6_run0_eq : (box12134_10_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_10_gram6_run0 := by decide +kernel

private theorem box12134_10_gram6_run : box12134_10_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_10_gram6_run0 :=
  box12134_10_gram6_run0_eq

private def box12134_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram6_run0 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram6_left : Option (Grid 12) := box12134_10_gram6_leftRows.map Grid.ofRows
private theorem box12134_10_gram6_left_eq : splitChild? row12134Orientation.signs box12134_10_gram6_run0 0 0 9 10 (70267208676881) false = box12134_10_gram6_left := by decide +kernel

private def box12134_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram6_run0 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram6_right : Option (Grid 12) := box12134_10_gram6_rightRows.map Grid.ofRows
private theorem box12134_10_gram6_right_eq : splitChild? row12134Orientation.signs box12134_10_gram6_run0 0 0 9 10 (70267208676881) true = box12134_10_gram6_right := by decide +kernel

private def box12134_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_10_gram7_run0 : Option (Grid 12) := box12134_10_gram7_run0Rows.map Grid.ofRows
private theorem box12134_10_gram7_run0_eq : (box12134_10_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_10_gram7_run0 := by decide +kernel

private theorem box12134_10_gram7_run : box12134_10_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_10_gram7_run0 :=
  box12134_10_gram7_run0_eq

def box12134_10_gram7 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_10_gram7_checked : box12134_10_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram7_run (by decide +kernel)

private def box12134_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram6_right.bind (run row12134Orientation.signs 8 0x93a443b9b3a7b7949783b4a987a3a893))).map Grid.toRows)
private def box12134_10_gram8_run0 : Option (Grid 12) := box12134_10_gram8_run0Rows.map Grid.ofRows
private theorem box12134_10_gram8_run0_eq : (box12134_10_gram6_right.bind (run row12134Orientation.signs 8 0x93a443b9b3a7b7949783b4a987a3a893)) = box12134_10_gram8_run0 := by decide +kernel

private theorem box12134_10_gram8_run : box12134_10_gram6_right.bind (run row12134Orientation.signs 8 0x93a443b9b3a7b7949783b4a987a3a893) = box12134_10_gram8_run0 :=
  box12134_10_gram8_run0_eq

def box12134_10_gram8 : Tree 12 := .close 8 0x93a443b9b3a7b7949783b4a987a3a893
private theorem box12134_10_gram8_checked : box12134_10_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram8_run (by decide +kernel)

def box12134_10_gram6 : Tree 12 := .split 2 0x978387a3 9 10 (70267208676881) box12134_10_gram7 box12134_10_gram8
private theorem box12134_10_gram6_checked : box12134_10_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram6_run box12134_10_gram6_left_eq box12134_10_gram6_right_eq box12134_10_gram7_checked box12134_10_gram8_checked

def box12134_10_gram4 : Tree 12 := .split 0 0x0 3 10 (-161990188302143) box12134_10_gram5 box12134_10_gram6
private theorem box12134_10_gram4_checked : box12134_10_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram4_run box12134_10_gram4_left_eq box12134_10_gram4_right_eq box12134_10_gram5_checked box12134_10_gram6_checked

private theorem box12134_10_gram9_run : box12134_10_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram3_right

private def box12134_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram3_right 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box12134_10_gram9_left : Option (Grid 12) := box12134_10_gram9_leftRows.map Grid.ofRows
private theorem box12134_10_gram9_left_eq : splitChild? row12134Orientation.signs box12134_10_gram3_right 0 0 3 10 (-161990188302143) false = box12134_10_gram9_left := by decide +kernel

private def box12134_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram3_right 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box12134_10_gram9_right : Option (Grid 12) := box12134_10_gram9_rightRows.map Grid.ofRows
private theorem box12134_10_gram9_right_eq : splitChild? row12134Orientation.signs box12134_10_gram3_right 0 0 3 10 (-161990188302143) true = box12134_10_gram9_right := by decide +kernel

private def box12134_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram9_left.bind (run row12134Orientation.signs 17 0xb1a7b794b194719491749183a1739743b4a98174978381738743849343a787a3a873))).map Grid.toRows)
private def box12134_10_gram10_run0 : Option (Grid 12) := box12134_10_gram10_run0Rows.map Grid.ofRows
private theorem box12134_10_gram10_run0_eq : (box12134_10_gram9_left.bind (run row12134Orientation.signs 17 0xb1a7b794b194719491749183a1739743b4a98174978381738743849343a787a3a873)) = box12134_10_gram10_run0 := by decide +kernel

private theorem box12134_10_gram10_run : box12134_10_gram9_left.bind (run row12134Orientation.signs 17 0xb1a7b794b194719491749183a1739743b4a98174978381738743849343a787a3a873) = box12134_10_gram10_run0 :=
  box12134_10_gram10_run0_eq

def box12134_10_gram10 : Tree 12 := .close 17 0xb1a7b794b194719491749183a1739743b4a98174978381738743849343a787a3a873
private theorem box12134_10_gram10_checked : box12134_10_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram10_run (by decide +kernel)

private def box12134_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_10_gram11_run0 : Option (Grid 12) := box12134_10_gram11_run0Rows.map Grid.ofRows
private theorem box12134_10_gram11_run0_eq : (box12134_10_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_10_gram11_run0 := by decide +kernel

private theorem box12134_10_gram11_run : box12134_10_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_10_gram11_run0 :=
  box12134_10_gram11_run0_eq

private def box12134_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram11_run0 0 0 9 10 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram11_left : Option (Grid 12) := box12134_10_gram11_leftRows.map Grid.ofRows
private theorem box12134_10_gram11_left_eq : splitChild? row12134Orientation.signs box12134_10_gram11_run0 0 0 9 10 (70267208676881) false = box12134_10_gram11_left := by decide +kernel

private def box12134_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram11_run0 0 0 9 10 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram11_right : Option (Grid 12) := box12134_10_gram11_rightRows.map Grid.ofRows
private theorem box12134_10_gram11_right_eq : splitChild? row12134Orientation.signs box12134_10_gram11_run0 0 0 9 10 (70267208676881) true = box12134_10_gram11_right := by decide +kernel

private def box12134_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram11_left.bind (run row12134Orientation.signs 11 0xa39797a3a397a9b49783b4a9a9b487a3b4a9a39797a4))).map Grid.toRows)
private def box12134_10_gram12_run0 : Option (Grid 12) := box12134_10_gram12_run0Rows.map Grid.ofRows
private theorem box12134_10_gram12_run0_eq : (box12134_10_gram11_left.bind (run row12134Orientation.signs 11 0xa39797a3a397a9b49783b4a9a9b487a3b4a9a39797a4)) = box12134_10_gram12_run0 := by decide +kernel

private theorem box12134_10_gram12_run : box12134_10_gram11_left.bind (run row12134Orientation.signs 11 0xa39797a3a397a9b49783b4a9a9b487a3b4a9a39797a4) = box12134_10_gram12_run0 :=
  box12134_10_gram12_run0_eq

def box12134_10_gram12 : Tree 12 := .close 11 0xa39797a3a397a9b49783b4a9a9b487a3b4a9a39797a4
private theorem box12134_10_gram12_checked : box12134_10_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram12_run (by decide +kernel)

private def box12134_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_10_gram13_run0 : Option (Grid 12) := box12134_10_gram13_run0Rows.map Grid.ofRows
private theorem box12134_10_gram13_run0_eq : (box12134_10_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_10_gram13_run0 := by decide +kernel

private theorem box12134_10_gram13_run : box12134_10_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_10_gram13_run0 :=
  box12134_10_gram13_run0_eq

private def box12134_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram13_run0 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram13_left : Option (Grid 12) := box12134_10_gram13_leftRows.map Grid.ofRows
private theorem box12134_10_gram13_left_eq : splitChild? row12134Orientation.signs box12134_10_gram13_run0 0 0 3 9 (93197953583196) false = box12134_10_gram13_left := by decide +kernel

private def box12134_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram13_run0 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram13_right : Option (Grid 12) := box12134_10_gram13_rightRows.map Grid.ofRows
private theorem box12134_10_gram13_right_eq : splitChild? row12134Orientation.signs box12134_10_gram13_run0 0 0 3 9 (93197953583196) true = box12134_10_gram13_right := by decide +kernel

private def box12134_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram13_left.bind (run row12134Orientation.signs 7 0xa04343b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_10_gram14_run0 : Option (Grid 12) := box12134_10_gram14_run0Rows.map Grid.ofRows
private theorem box12134_10_gram14_run0_eq : (box12134_10_gram13_left.bind (run row12134Orientation.signs 7 0xa04343b9b3a7b794978387a3a893)) = box12134_10_gram14_run0 := by decide +kernel

private theorem box12134_10_gram14_run : box12134_10_gram13_left.bind (run row12134Orientation.signs 7 0xa04343b9b3a7b794978387a3a893) = box12134_10_gram14_run0 :=
  box12134_10_gram14_run0_eq

def box12134_10_gram14 : Tree 12 := .close 7 0xa04343b9b3a7b794978387a3a893
private theorem box12134_10_gram14_checked : box12134_10_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram14_run (by decide +kernel)

private theorem box12134_10_gram15_run : box12134_10_gram13_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram13_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram13_right

private def box12134_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram13_right 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box12134_10_gram15_left : Option (Grid 12) := box12134_10_gram15_leftRows.map Grid.ofRows
private theorem box12134_10_gram15_left_eq : splitChild? row12134Orientation.signs box12134_10_gram13_right 0 0 3 10 (-139059443395828) false = box12134_10_gram15_left := by decide +kernel

private def box12134_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram13_right 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box12134_10_gram15_right : Option (Grid 12) := box12134_10_gram15_rightRows.map Grid.ofRows
private theorem box12134_10_gram15_right_eq : splitChild? row12134Orientation.signs box12134_10_gram13_right 0 0 3 10 (-139059443395828) true = box12134_10_gram15_right := by decide +kernel

private def box12134_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram15_left.bind (run row12134Orientation.signs 8 0x43b9b3a7b79497a3978343a787a3a893))).map Grid.toRows)
private def box12134_10_gram16_run0 : Option (Grid 12) := box12134_10_gram16_run0Rows.map Grid.ofRows
private theorem box12134_10_gram16_run0_eq : (box12134_10_gram15_left.bind (run row12134Orientation.signs 8 0x43b9b3a7b79497a3978343a787a3a893)) = box12134_10_gram16_run0 := by decide +kernel

private theorem box12134_10_gram16_run : box12134_10_gram15_left.bind (run row12134Orientation.signs 8 0x43b9b3a7b79497a3978343a787a3a893) = box12134_10_gram16_run0 :=
  box12134_10_gram16_run0_eq

def box12134_10_gram16 : Tree 12 := .close 8 0x43b9b3a7b79497a3978343a787a3a893
private theorem box12134_10_gram16_checked : box12134_10_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram16_run (by decide +kernel)

private def box12134_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram15_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893))).map Grid.toRows)
private def box12134_10_gram17_run0 : Option (Grid 12) := box12134_10_gram17_run0Rows.map Grid.ofRows
private theorem box12134_10_gram17_run0_eq : (box12134_10_gram15_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893)) = box12134_10_gram17_run0 := by decide +kernel

private theorem box12134_10_gram17_run : box12134_10_gram15_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794978387a3a893) = box12134_10_gram17_run0 :=
  box12134_10_gram17_run0_eq

def box12134_10_gram17 : Tree 12 := .close 7 0x304143b9b3a7b794978387a3a893
private theorem box12134_10_gram17_checked : box12134_10_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram17_run (by decide +kernel)

def box12134_10_gram15 : Tree 12 := .split 0 0x0 3 10 (-139059443395828) box12134_10_gram16 box12134_10_gram17
private theorem box12134_10_gram15_checked : box12134_10_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram15_run box12134_10_gram15_left_eq box12134_10_gram15_right_eq box12134_10_gram16_checked box12134_10_gram17_checked

def box12134_10_gram13 : Tree 12 := .split 1 0xb4a9 3 9 (93197953583196) box12134_10_gram14 box12134_10_gram15
private theorem box12134_10_gram13_checked : box12134_10_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram13_run box12134_10_gram13_left_eq box12134_10_gram13_right_eq box12134_10_gram14_checked box12134_10_gram15_checked

def box12134_10_gram11 : Tree 12 := .split 2 0x978387a3 9 10 (70267208676881) box12134_10_gram12 box12134_10_gram13
private theorem box12134_10_gram11_checked : box12134_10_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram11_run box12134_10_gram11_left_eq box12134_10_gram11_right_eq box12134_10_gram12_checked box12134_10_gram13_checked

def box12134_10_gram9 : Tree 12 := .split 0 0x0 3 10 (-161990188302143) box12134_10_gram10 box12134_10_gram11
private theorem box12134_10_gram9_checked : box12134_10_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram9_run box12134_10_gram9_left_eq box12134_10_gram9_right_eq box12134_10_gram10_checked box12134_10_gram11_checked

def box12134_10_gram3 : Tree 12 := .split 1 0x97a4 3 9 (70267208676881) box12134_10_gram4 box12134_10_gram9
private theorem box12134_10_gram3_checked : box12134_10_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram3_run box12134_10_gram3_left_eq box12134_10_gram3_right_eq box12134_10_gram4_checked box12134_10_gram9_checked

private def box12134_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_10_gram18_run0 : Option (Grid 12) := box12134_10_gram18_run0Rows.map Grid.ofRows
private theorem box12134_10_gram18_run0_eq : (box12134_10_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_10_gram18_run0 := by decide +kernel

private theorem box12134_10_gram18_run : box12134_10_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_10_gram18_run0 :=
  box12134_10_gram18_run0_eq

private def box12134_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram18_run0 0 0 3 9 (70267208676881) false).map Grid.toRows)
private def box12134_10_gram18_left : Option (Grid 12) := box12134_10_gram18_leftRows.map Grid.ofRows
private theorem box12134_10_gram18_left_eq : splitChild? row12134Orientation.signs box12134_10_gram18_run0 0 0 3 9 (70267208676881) false = box12134_10_gram18_left := by decide +kernel

private def box12134_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram18_run0 0 0 3 9 (70267208676881) true).map Grid.toRows)
private def box12134_10_gram18_right : Option (Grid 12) := box12134_10_gram18_rightRows.map Grid.ofRows
private theorem box12134_10_gram18_right_eq : splitChild? row12134Orientation.signs box12134_10_gram18_run0 0 0 3 9 (70267208676881) true = box12134_10_gram18_right := by decide +kernel

private theorem box12134_10_gram19_run : box12134_10_gram18_left.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram18_left :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram18_left

private def box12134_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram18_left 0 0 9 10 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram19_left : Option (Grid 12) := box12134_10_gram19_leftRows.map Grid.ofRows
private theorem box12134_10_gram19_left_eq : splitChild? row12134Orientation.signs box12134_10_gram18_left 0 0 9 10 (161990188302143) false = box12134_10_gram19_left := by decide +kernel

private def box12134_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram18_left 0 0 9 10 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram19_right : Option (Grid 12) := box12134_10_gram19_rightRows.map Grid.ofRows
private theorem box12134_10_gram19_right_eq : splitChild? row12134Orientation.signs box12134_10_gram18_left 0 0 9 10 (161990188302143) true = box12134_10_gram19_right := by decide +kernel

private def box12134_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram19_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394))).map Grid.toRows)
private def box12134_10_gram20_run0 : Option (Grid 12) := box12134_10_gram20_run0Rows.map Grid.ofRows
private theorem box12134_10_gram20_run0_eq : (box12134_10_gram19_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394)) = box12134_10_gram20_run0 := by decide +kernel

private theorem box12134_10_gram20_run : box12134_10_gram19_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394) = box12134_10_gram20_run0 :=
  box12134_10_gram20_run0_eq

private def box12134_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram20_run0 0 0 3 10 (-151848104764719) false).map Grid.toRows)
private def box12134_10_gram20_left : Option (Grid 12) := box12134_10_gram20_leftRows.map Grid.ofRows
private theorem box12134_10_gram20_left_eq : splitChild? row12134Orientation.signs box12134_10_gram20_run0 0 0 3 10 (-151848104764719) false = box12134_10_gram20_left := by decide +kernel

private def box12134_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram20_run0 0 0 3 10 (-151848104764719) true).map Grid.toRows)
private def box12134_10_gram20_right : Option (Grid 12) := box12134_10_gram20_rightRows.map Grid.ofRows
private theorem box12134_10_gram20_right_eq : splitChild? row12134Orientation.signs box12134_10_gram20_run0 0 0 3 10 (-151848104764719) true = box12134_10_gram20_right := by decide +kernel

private def box12134_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram20_left.bind (run row12134Orientation.signs 17 0x40314370431040737043403143104073403143bab3947083b3a743a787a3a893a873))).map Grid.toRows)
private def box12134_10_gram21_run0 : Option (Grid 12) := box12134_10_gram21_run0Rows.map Grid.ofRows
private theorem box12134_10_gram21_run0_eq : (box12134_10_gram20_left.bind (run row12134Orientation.signs 17 0x40314370431040737043403143104073403143bab3947083b3a743a787a3a893a873)) = box12134_10_gram21_run0 := by decide +kernel

private theorem box12134_10_gram21_run : box12134_10_gram20_left.bind (run row12134Orientation.signs 17 0x40314370431040737043403143104073403143bab3947083b3a743a787a3a893a873) = box12134_10_gram21_run0 :=
  box12134_10_gram21_run0_eq

def box12134_10_gram21 : Tree 12 := .close 17 0x40314370431040737043403143104073403143bab3947083b3a743a787a3a893a873
private theorem box12134_10_gram21_checked : box12134_10_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram21_run (by decide +kernel)

private def box12134_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram20_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_10_gram22_run0 : Option (Grid 12) := box12134_10_gram22_run0Rows.map Grid.ofRows
private theorem box12134_10_gram22_run0_eq : (box12134_10_gram20_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_10_gram22_run0 := by decide +kernel

private theorem box12134_10_gram22_run : box12134_10_gram20_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_10_gram22_run0 :=
  box12134_10_gram22_run0_eq

private def box12134_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram22_run0 0 0 3 9 (47336463770565) false).map Grid.toRows)
private def box12134_10_gram22_left : Option (Grid 12) := box12134_10_gram22_leftRows.map Grid.ofRows
private theorem box12134_10_gram22_left_eq : splitChild? row12134Orientation.signs box12134_10_gram22_run0 0 0 3 9 (47336463770565) false = box12134_10_gram22_left := by decide +kernel

private def box12134_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram22_run0 0 0 3 9 (47336463770565) true).map Grid.toRows)
private def box12134_10_gram22_right : Option (Grid 12) := box12134_10_gram22_rightRows.map Grid.ofRows
private theorem box12134_10_gram22_right_eq : splitChild? row12134Orientation.signs box12134_10_gram22_run0 0 0 3 9 (47336463770565) true = box12134_10_gram22_right := by decide +kernel

private def box12134_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram22_left.bind (run row12134Orientation.signs 3 0xa04343b9b394))).map Grid.toRows)
private def box12134_10_gram23_run0 : Option (Grid 12) := box12134_10_gram23_run0Rows.map Grid.ofRows
private theorem box12134_10_gram23_run0_eq : (box12134_10_gram22_left.bind (run row12134Orientation.signs 3 0xa04343b9b394)) = box12134_10_gram23_run0 := by decide +kernel

private theorem box12134_10_gram23_run : box12134_10_gram22_left.bind (run row12134Orientation.signs 3 0xa04343b9b394) = box12134_10_gram23_run0 :=
  box12134_10_gram23_run0_eq

def box12134_10_gram23 : Tree 12 := .close 3 0xa04343b9b394
private theorem box12134_10_gram23_checked : box12134_10_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram23_run (by decide +kernel)

private def box12134_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram22_right.bind (run row12134Orientation.signs 6 0x43bab3949783708387a3a893))).map Grid.toRows)
private def box12134_10_gram24_run0 : Option (Grid 12) := box12134_10_gram24_run0Rows.map Grid.ofRows
private theorem box12134_10_gram24_run0_eq : (box12134_10_gram22_right.bind (run row12134Orientation.signs 6 0x43bab3949783708387a3a893)) = box12134_10_gram24_run0 := by decide +kernel

private theorem box12134_10_gram24_run : box12134_10_gram22_right.bind (run row12134Orientation.signs 6 0x43bab3949783708387a3a893) = box12134_10_gram24_run0 :=
  box12134_10_gram24_run0_eq

private def box12134_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram24_run0 0 0 9 10 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram24_left : Option (Grid 12) := box12134_10_gram24_leftRows.map Grid.ofRows
private theorem box12134_10_gram24_left_eq : splitChild? row12134Orientation.signs box12134_10_gram24_run0 0 0 9 10 (139059443395827) false = box12134_10_gram24_left := by decide +kernel

private def box12134_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram24_run0 0 0 9 10 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram24_right : Option (Grid 12) := box12134_10_gram24_rightRows.map Grid.ofRows
private theorem box12134_10_gram24_right_eq : splitChild? row12134Orientation.signs box12134_10_gram24_run0 0 0 9 10 (139059443395827) true = box12134_10_gram24_right := by decide +kernel

private def box12134_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram24_left.bind (run row12134Orientation.signs 3 0x93a7a39797a3))).map Grid.toRows)
private def box12134_10_gram25_run0 : Option (Grid 12) := box12134_10_gram25_run0Rows.map Grid.ofRows
private theorem box12134_10_gram25_run0_eq : (box12134_10_gram24_left.bind (run row12134Orientation.signs 3 0x93a7a39797a3)) = box12134_10_gram25_run0 := by decide +kernel

private theorem box12134_10_gram25_run : box12134_10_gram24_left.bind (run row12134Orientation.signs 3 0x93a7a39797a3) = box12134_10_gram25_run0 :=
  box12134_10_gram25_run0_eq

def box12134_10_gram25 : Tree 12 := .close 3 0x93a7a39797a3
private theorem box12134_10_gram25_checked : box12134_10_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram25_run (by decide +kernel)

private def box12134_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram24_right.bind (run row12134Orientation.signs 4 0x7043403143b9b4a9))).map Grid.toRows)
private def box12134_10_gram26_run0 : Option (Grid 12) := box12134_10_gram26_run0Rows.map Grid.ofRows
private theorem box12134_10_gram26_run0_eq : (box12134_10_gram24_right.bind (run row12134Orientation.signs 4 0x7043403143b9b4a9)) = box12134_10_gram26_run0 := by decide +kernel

private theorem box12134_10_gram26_run : box12134_10_gram24_right.bind (run row12134Orientation.signs 4 0x7043403143b9b4a9) = box12134_10_gram26_run0 :=
  box12134_10_gram26_run0_eq

def box12134_10_gram26 : Tree 12 := .close 4 0x7043403143b9b4a9
private theorem box12134_10_gram26_checked : box12134_10_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram26_run (by decide +kernel)

def box12134_10_gram24 : Tree 12 := .split 6 0x43bab3949783708387a3a893 9 10 (139059443395827) box12134_10_gram25 box12134_10_gram26
private theorem box12134_10_gram24_checked : box12134_10_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram24_run box12134_10_gram24_left_eq box12134_10_gram24_right_eq box12134_10_gram25_checked box12134_10_gram26_checked

def box12134_10_gram22 : Tree 12 := .split 1 0xb3a7 3 9 (47336463770565) box12134_10_gram23 box12134_10_gram24
private theorem box12134_10_gram22_checked : box12134_10_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram22_run box12134_10_gram22_left_eq box12134_10_gram22_right_eq box12134_10_gram23_checked box12134_10_gram24_checked

def box12134_10_gram20 : Tree 12 := .split 3 0x97bab4a9a394 3 10 (-151848104764719) box12134_10_gram21 box12134_10_gram22
private theorem box12134_10_gram20_checked : box12134_10_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram20_run box12134_10_gram20_left_eq box12134_10_gram20_right_eq box12134_10_gram21_checked box12134_10_gram22_checked

private def box12134_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram19_right.bind (run row12134Orientation.signs 8 0xa09595809031917497ba97a595ba91a4))).map Grid.toRows)
private def box12134_10_gram27_run0 : Option (Grid 12) := box12134_10_gram27_run0Rows.map Grid.ofRows
private theorem box12134_10_gram27_run0_eq : (box12134_10_gram19_right.bind (run row12134Orientation.signs 8 0xa09595809031917497ba97a595ba91a4)) = box12134_10_gram27_run0 := by decide +kernel

private theorem box12134_10_gram27_run : box12134_10_gram19_right.bind (run row12134Orientation.signs 8 0xa09595809031917497ba97a595ba91a4) = box12134_10_gram27_run0 :=
  box12134_10_gram27_run0_eq

def box12134_10_gram27 : Tree 12 := .close 8 0xa09595809031917497ba97a595ba91a4
private theorem box12134_10_gram27_checked : box12134_10_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram27_run (by decide +kernel)

def box12134_10_gram19 : Tree 12 := .split 0 0x0 9 10 (161990188302143) box12134_10_gram20 box12134_10_gram27
private theorem box12134_10_gram19_checked : box12134_10_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram19_run box12134_10_gram19_left_eq box12134_10_gram19_right_eq box12134_10_gram20_checked box12134_10_gram27_checked

private def box12134_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram18_right.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_10_gram28_run0 : Option (Grid 12) := box12134_10_gram28_run0Rows.map Grid.ofRows
private theorem box12134_10_gram28_run0_eq : (box12134_10_gram18_right.bind (run row12134Orientation.signs 1 0xa394)) = box12134_10_gram28_run0 := by decide +kernel

private theorem box12134_10_gram28_run : box12134_10_gram18_right.bind (run row12134Orientation.signs 1 0xa394) = box12134_10_gram28_run0 :=
  box12134_10_gram28_run0_eq

private def box12134_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram28_run0 0 0 9 10 (161990188302143) false).map Grid.toRows)
private def box12134_10_gram28_left : Option (Grid 12) := box12134_10_gram28_leftRows.map Grid.ofRows
private theorem box12134_10_gram28_left_eq : splitChild? row12134Orientation.signs box12134_10_gram28_run0 0 0 9 10 (161990188302143) false = box12134_10_gram28_left := by decide +kernel

private def box12134_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram28_run0 0 0 9 10 (161990188302143) true).map Grid.toRows)
private def box12134_10_gram28_right : Option (Grid 12) := box12134_10_gram28_rightRows.map Grid.ofRows
private theorem box12134_10_gram28_right_eq : splitChild? row12134Orientation.signs box12134_10_gram28_run0 0 0 9 10 (161990188302143) true = box12134_10_gram28_right := by decide +kernel

private def box12134_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram28_left.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_10_gram29_run0 : Option (Grid 12) := box12134_10_gram29_run0Rows.map Grid.ofRows
private theorem box12134_10_gram29_run0_eq : (box12134_10_gram28_left.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_10_gram29_run0 := by decide +kernel

private theorem box12134_10_gram29_run : box12134_10_gram28_left.bind (run row12134Orientation.signs 1 0x97ba) = box12134_10_gram29_run0 :=
  box12134_10_gram29_run0_eq

private def box12134_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram29_run0 0 0 3 10 (-155876755159764) false).map Grid.toRows)
private def box12134_10_gram29_left : Option (Grid 12) := box12134_10_gram29_leftRows.map Grid.ofRows
private theorem box12134_10_gram29_left_eq : splitChild? row12134Orientation.signs box12134_10_gram29_run0 0 0 3 10 (-155876755159764) false = box12134_10_gram29_left := by decide +kernel

private def box12134_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram29_run0 0 0 3 10 (-155876755159764) true).map Grid.toRows)
private def box12134_10_gram29_right : Option (Grid 12) := box12134_10_gram29_rightRows.map Grid.ofRows
private theorem box12134_10_gram29_right_eq : splitChild? row12134Orientation.signs box12134_10_gram29_run0 0 0 3 10 (-155876755159764) true = box12134_10_gram29_right := by decide +kernel

private def box12134_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram29_left.bind (run row12134Orientation.signs 20 0x9743974174304310719497834073874370314031719484939783708343a1a19487a391a3a893a873))).map Grid.toRows)
private def box12134_10_gram30_run0 : Option (Grid 12) := box12134_10_gram30_run0Rows.map Grid.ofRows
private theorem box12134_10_gram30_run0_eq : (box12134_10_gram29_left.bind (run row12134Orientation.signs 20 0x9743974174304310719497834073874370314031719484939783708343a1a19487a391a3a893a873)) = box12134_10_gram30_run0 := by decide +kernel

private theorem box12134_10_gram30_run : box12134_10_gram29_left.bind (run row12134Orientation.signs 20 0x9743974174304310719497834073874370314031719484939783708343a1a19487a391a3a893a873) = box12134_10_gram30_run0 :=
  box12134_10_gram30_run0_eq

def box12134_10_gram30 : Tree 12 := .close 20 0x9743974174304310719497834073874370314031719484939783708343a1a19487a391a3a893a873
private theorem box12134_10_gram30_checked : box12134_10_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram30_run (by decide +kernel)

private theorem box12134_10_gram31_run : box12134_10_gram29_right.bind (run row12134Orientation.signs 0 0x0) = box12134_10_gram29_right :=
  run_from_zero row12134Orientation.signs 0 box12134_10_gram29_right

private def box12134_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram29_right 0 0 3 9 (93197953583196) false).map Grid.toRows)
private def box12134_10_gram31_left : Option (Grid 12) := box12134_10_gram31_leftRows.map Grid.ofRows
private theorem box12134_10_gram31_left_eq : splitChild? row12134Orientation.signs box12134_10_gram29_right 0 0 3 9 (93197953583196) false = box12134_10_gram31_left := by decide +kernel

private def box12134_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram29_right 0 0 3 9 (93197953583196) true).map Grid.toRows)
private def box12134_10_gram31_right : Option (Grid 12) := box12134_10_gram31_rightRows.map Grid.ofRows
private theorem box12134_10_gram31_right_eq : splitChild? row12134Orientation.signs box12134_10_gram29_right 0 0 3 9 (93197953583196) true = box12134_10_gram31_right := by decide +kernel

private def box12134_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram31_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_10_gram32_run0 : Option (Grid 12) := box12134_10_gram32_run0Rows.map Grid.ofRows
private theorem box12134_10_gram32_run0_eq : (box12134_10_gram31_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_10_gram32_run0 := by decide +kernel

private theorem box12134_10_gram32_run : box12134_10_gram31_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_10_gram32_run0 :=
  box12134_10_gram32_run0_eq

private def box12134_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram32_run0 0 0 9 10 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram32_left : Option (Grid 12) := box12134_10_gram32_leftRows.map Grid.ofRows
private theorem box12134_10_gram32_left_eq : splitChild? row12134Orientation.signs box12134_10_gram32_run0 0 0 9 10 (139059443395827) false = box12134_10_gram32_left := by decide +kernel

private def box12134_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram32_run0 0 0 9 10 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram32_right : Option (Grid 12) := box12134_10_gram32_rightRows.map Grid.ofRows
private theorem box12134_10_gram32_right_eq : splitChild? row12134Orientation.signs box12134_10_gram32_run0 0 0 9 10 (139059443395827) true = box12134_10_gram32_right := by decide +kernel

private def box12134_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram32_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497ba43bab4a9))).map Grid.toRows)
private def box12134_10_gram33_run0 : Option (Grid 12) := box12134_10_gram33_run0Rows.map Grid.ofRows
private theorem box12134_10_gram33_run0_eq : (box12134_10_gram32_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497ba43bab4a9)) = box12134_10_gram33_run0 := by decide +kernel

private theorem box12134_10_gram33_run : box12134_10_gram32_left.bind (run row12134Orientation.signs 7 0xb3a9b3a7b794b39497ba43bab4a9) = box12134_10_gram33_run0 :=
  box12134_10_gram33_run0_eq

def box12134_10_gram33 : Tree 12 := .close 7 0xb3a9b3a7b794b39497ba43bab4a9
private theorem box12134_10_gram33_checked : box12134_10_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram33_run (by decide +kernel)

private def box12134_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram32_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893))).map Grid.toRows)
private def box12134_10_gram34_run0 : Option (Grid 12) := box12134_10_gram34_run0Rows.map Grid.ofRows
private theorem box12134_10_gram34_run0_eq : (box12134_10_gram32_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893)) = box12134_10_gram34_run0 := by decide +kernel

private theorem box12134_10_gram34_run : box12134_10_gram32_right.bind (run row12134Orientation.signs 8 0x43b9b3a7b794b3949783b4a987a3a893) = box12134_10_gram34_run0 :=
  box12134_10_gram34_run0_eq

def box12134_10_gram34 : Tree 12 := .close 8 0x43b9b3a7b794b3949783b4a987a3a893
private theorem box12134_10_gram34_checked : box12134_10_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram34_run (by decide +kernel)

def box12134_10_gram32 : Tree 12 := .split 3 0x978387a3a893 9 10 (139059443395827) box12134_10_gram33 box12134_10_gram34
private theorem box12134_10_gram32_checked : box12134_10_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram32_run box12134_10_gram32_left_eq box12134_10_gram32_right_eq box12134_10_gram33_checked box12134_10_gram34_checked

private def box12134_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram31_right.bind (run row12134Orientation.signs 9 0x90a3a073903191837083817387a3a8938193))).map Grid.toRows)
private def box12134_10_gram35_run0 : Option (Grid 12) := box12134_10_gram35_run0Rows.map Grid.ofRows
private theorem box12134_10_gram35_run0_eq : (box12134_10_gram31_right.bind (run row12134Orientation.signs 9 0x90a3a073903191837083817387a3a8938193)) = box12134_10_gram35_run0 := by decide +kernel

private theorem box12134_10_gram35_run : box12134_10_gram31_right.bind (run row12134Orientation.signs 9 0x90a3a073903191837083817387a3a8938193) = box12134_10_gram35_run0 :=
  box12134_10_gram35_run0_eq

private def box12134_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram35_run0 0 0 9 10 (139059443395827) false).map Grid.toRows)
private def box12134_10_gram35_left : Option (Grid 12) := box12134_10_gram35_leftRows.map Grid.ofRows
private theorem box12134_10_gram35_left_eq : splitChild? row12134Orientation.signs box12134_10_gram35_run0 0 0 9 10 (139059443395827) false = box12134_10_gram35_left := by decide +kernel

private def box12134_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_10_gram35_run0 0 0 9 10 (139059443395827) true).map Grid.toRows)
private def box12134_10_gram35_right : Option (Grid 12) := box12134_10_gram35_rightRows.map Grid.ofRows
private theorem box12134_10_gram35_right_eq : splitChild? row12134Orientation.signs box12134_10_gram35_run0 0 0 9 10 (139059443395827) true = box12134_10_gram35_right := by decide +kernel

private def box12134_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram35_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9))).map Grid.toRows)
private def box12134_10_gram36_run0 : Option (Grid 12) := box12134_10_gram36_run0Rows.map Grid.ofRows
private theorem box12134_10_gram36_run0_eq : (box12134_10_gram35_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9)) = box12134_10_gram36_run0 := by decide +kernel

private theorem box12134_10_gram36_run : box12134_10_gram35_left.bind (run row12134Orientation.signs 8 0x943143b9b3a7b7949174978397bab4a9) = box12134_10_gram36_run0 :=
  box12134_10_gram36_run0_eq

def box12134_10_gram36 : Tree 12 := .close 8 0x943143b9b3a7b7949174978397bab4a9
private theorem box12134_10_gram36_checked : box12134_10_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box12134_10_gram36_run (by decide +kernel)

private def box12134_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram35_right.bind (run row12134Orientation.signs 13 0x917497839183817387a1a871a89091a4a19487a390a3a093a890))).map Grid.toRows)
private def box12134_10_gram37_run0 : Option (Grid 12) := box12134_10_gram37_run0Rows.map Grid.ofRows
private theorem box12134_10_gram37_run0_eq : (box12134_10_gram35_right.bind (run row12134Orientation.signs 13 0x917497839183817387a1a871a89091a4a19487a390a3a093a890)) = box12134_10_gram37_run0 := by decide +kernel

private theorem box12134_10_gram37_run : box12134_10_gram35_right.bind (run row12134Orientation.signs 13 0x917497839183817387a1a871a89091a4a19487a390a3a093a890) = box12134_10_gram37_run0 :=
  box12134_10_gram37_run0_eq

def box12134_10_gram37 : Tree 12 := .close 13 0x917497839183817387a1a871a89091a4a19487a390a3a093a890
private theorem box12134_10_gram37_checked : box12134_10_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram37_run (by decide +kernel)

def box12134_10_gram35 : Tree 12 := .split 9 0x90a3a073903191837083817387a3a8938193 9 10 (139059443395827) box12134_10_gram36 box12134_10_gram37
private theorem box12134_10_gram35_checked : box12134_10_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram35_run box12134_10_gram35_left_eq box12134_10_gram35_right_eq box12134_10_gram36_checked box12134_10_gram37_checked

def box12134_10_gram31 : Tree 12 := .split 0 0x0 3 9 (93197953583196) box12134_10_gram32 box12134_10_gram35
private theorem box12134_10_gram31_checked : box12134_10_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram31_run box12134_10_gram31_left_eq box12134_10_gram31_right_eq box12134_10_gram32_checked box12134_10_gram35_checked

def box12134_10_gram29 : Tree 12 := .split 1 0x97ba 3 10 (-155876755159764) box12134_10_gram30 box12134_10_gram31
private theorem box12134_10_gram29_checked : box12134_10_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram29_run box12134_10_gram29_left_eq box12134_10_gram29_right_eq box12134_10_gram30_checked box12134_10_gram31_checked

private def box12134_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram28_right.bind (run row12134Orientation.signs 32 0xa8718741849084a971a881a7a194917487a3819391839031a85081a797a5a895a194917487a391a3a0935083903197ba95ba53a997a5a89595a491a4a394a19491a3))).map Grid.toRows)
private def box12134_10_gram38_run0 : Option (Grid 12) := box12134_10_gram38_run0Rows.map Grid.ofRows
private theorem box12134_10_gram38_run0_eq : (box12134_10_gram28_right.bind (run row12134Orientation.signs 32 0xa8718741849084a971a881a7a194917487a3819391839031a85081a797a5a895a194917487a391a3a0935083903197ba95ba53a997a5a89595a491a4a394a19491a3)) = box12134_10_gram38_run0 := by decide +kernel

private def box12134_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_10_gram38_run0.bind (run row12134Orientation.signs 1 0xa871))).map Grid.toRows)
private def box12134_10_gram38_run32 : Option (Grid 12) := box12134_10_gram38_run32Rows.map Grid.ofRows
private theorem box12134_10_gram38_run32_eq : (box12134_10_gram38_run0.bind (run row12134Orientation.signs 1 0xa871)) = box12134_10_gram38_run32 := by decide +kernel

private theorem box12134_10_gram38_run : box12134_10_gram28_right.bind (run row12134Orientation.signs 33 0xa8718741849084a971a881a7a194917487a3819391839031a85081a797a5a895a194917487a391a3a0935083903197ba95ba53a997a5a89595a491a4a394a19491a3) = box12134_10_gram38_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0xa8718741849084a971a881a7a194917487a3819391839031a85081a797a5a895a194917487a391a3a0935083903197ba95ba53a997a5a89595a491a4a394a19491a3 box12134_10_gram38_run0_eq (box12134_10_gram38_run32_eq)

def box12134_10_gram38 : Tree 12 := .close 33 0xa8718741849084a971a881a7a194917487a3819391839031a85081a797a5a895a194917487a391a3a0935083903197ba95ba53a997a5a89595a491a4a394a19491a3
private theorem box12134_10_gram38_checked : box12134_10_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box12134_10_gram38_run (by decide +kernel)

def box12134_10_gram28 : Tree 12 := .split 1 0xa394 9 10 (161990188302143) box12134_10_gram29 box12134_10_gram38
private theorem box12134_10_gram28_checked : box12134_10_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram28_run box12134_10_gram28_left_eq box12134_10_gram28_right_eq box12134_10_gram29_checked box12134_10_gram38_checked

def box12134_10_gram18 : Tree 12 := .split 1 0x91a4 3 9 (70267208676881) box12134_10_gram19 box12134_10_gram28
private theorem box12134_10_gram18_checked : box12134_10_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_10_gram18_run box12134_10_gram18_left_eq box12134_10_gram18_right_eq box12134_10_gram19_checked box12134_10_gram28_checked

def box12134_10_gram2 : Tree 12 := .split 2 0x43a7a173 9 10 (116128698489512) box12134_10_gram3 box12134_10_gram18
theorem box12134_10_gram2_checked : box12134_10_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_10_gram2_run box12134_10_gram2_left_eq box12134_10_gram2_right_eq box12134_10_gram3_checked box12134_10_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
