module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram1_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_13_gram2_run0 : Option (Grid 12) := box12134_13_gram2_run0Rows.map Grid.ofRows
private theorem box12134_13_gram2_run0_eq : (box12134_13_gram1_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_13_gram2_run0 := by decide +kernel

private theorem box12134_13_gram2_run : box12134_13_gram1_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_13_gram2_run0 :=
  box12134_13_gram2_run0_eq

private def box12134_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram2_run0 0 0 9 10 (118321138968950) false).map Grid.toRows)
private def box12134_13_gram2_left : Option (Grid 12) := box12134_13_gram2_leftRows.map Grid.ofRows
private theorem box12134_13_gram2_left_eq : splitChild? row12134Orientation.signs box12134_13_gram2_run0 0 0 9 10 (118321138968950) false = box12134_13_gram2_left := by decide +kernel

private def box12134_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram2_run0 0 0 9 10 (118321138968950) true).map Grid.toRows)
private def box12134_13_gram2_right : Option (Grid 12) := box12134_13_gram2_rightRows.map Grid.ofRows
private theorem box12134_13_gram2_right_eq : splitChild? row12134Orientation.signs box12134_13_gram2_run0 0 0 9 10 (118321138968950) true = box12134_13_gram2_right := by decide +kernel

private def box12134_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_13_gram3_run0 : Option (Grid 12) := box12134_13_gram3_run0Rows.map Grid.ofRows
private theorem box12134_13_gram3_run0_eq : (box12134_13_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_13_gram3_run0 := by decide +kernel

private theorem box12134_13_gram3_run : box12134_13_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_13_gram3_run0 :=
  box12134_13_gram3_run0_eq

private def box12134_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram3_run0 0 0 3 9 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram3_left : Option (Grid 12) := box12134_13_gram3_leftRows.map Grid.ofRows
private theorem box12134_13_gram3_left_eq : splitChild? row12134Orientation.signs box12134_13_gram3_run0 0 0 3 9 (73001715535639) false = box12134_13_gram3_left := by decide +kernel

private def box12134_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram3_run0 0 0 3 9 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram3_right : Option (Grid 12) := box12134_13_gram3_rightRows.map Grid.ofRows
private theorem box12134_13_gram3_right_eq : splitChild? row12134Orientation.signs box12134_13_gram3_run0 0 0 3 9 (73001715535639) true = box12134_13_gram3_right := by decide +kernel

private theorem box12134_13_gram4_run : box12134_13_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram3_left

private def box12134_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram3_left 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12134_13_gram4_left : Option (Grid 12) := box12134_13_gram4_leftRows.map Grid.ofRows
private theorem box12134_13_gram4_left_eq : splitChild? row12134Orientation.signs box12134_13_gram3_left 0 0 3 10 (-163640562402262) false = box12134_13_gram4_left := by decide +kernel

private def box12134_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram3_left 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12134_13_gram4_right : Option (Grid 12) := box12134_13_gram4_rightRows.map Grid.ofRows
private theorem box12134_13_gram4_right_eq : splitChild? row12134Orientation.signs box12134_13_gram3_left 0 0 3 10 (-163640562402262) true = box12134_13_gram4_right := by decide +kernel

private def box12134_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram4_left.bind (run row12134Orientation.signs 20 0x97839743974197ba91a7b79487a39783a943914343a1b4a993a4a39487a3a893a873a173a94343a1))).map Grid.toRows)
private def box12134_13_gram5_run0 : Option (Grid 12) := box12134_13_gram5_run0Rows.map Grid.ofRows
private theorem box12134_13_gram5_run0_eq : (box12134_13_gram4_left.bind (run row12134Orientation.signs 20 0x97839743974197ba91a7b79487a39783a943914343a1b4a993a4a39487a3a893a873a173a94343a1)) = box12134_13_gram5_run0 := by decide +kernel

private theorem box12134_13_gram5_run : box12134_13_gram4_left.bind (run row12134Orientation.signs 20 0x97839743974197ba91a7b79487a39783a943914343a1b4a993a4a39487a3a893a873a173a94343a1) = box12134_13_gram5_run0 :=
  box12134_13_gram5_run0_eq

def box12134_13_gram5 : Tree 12 := .close 20 0x97839743974197ba91a7b79487a39783a943914343a1b4a993a4a39487a3a893a873a173a94343a1
private theorem box12134_13_gram5_checked : box12134_13_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram5_run (by decide +kernel)

private def box12134_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_13_gram6_run0 : Option (Grid 12) := box12134_13_gram6_run0Rows.map Grid.ofRows
private theorem box12134_13_gram6_run0_eq : (box12134_13_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_13_gram6_run0 := by decide +kernel

private theorem box12134_13_gram6_run : box12134_13_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_13_gram6_run0 :=
  box12134_13_gram6_run0_eq

private def box12134_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram6_run0 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram6_left : Option (Grid 12) := box12134_13_gram6_leftRows.map Grid.ofRows
private theorem box12134_13_gram6_left_eq : splitChild? row12134Orientation.signs box12134_13_gram6_run0 0 0 9 10 (73001715535639) false = box12134_13_gram6_left := by decide +kernel

private def box12134_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram6_run0 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram6_right : Option (Grid 12) := box12134_13_gram6_rightRows.map Grid.ofRows
private theorem box12134_13_gram6_right_eq : splitChild? row12134Orientation.signs box12134_13_gram6_run0 0 0 9 10 (73001715535639) true = box12134_13_gram6_right := by decide +kernel

private def box12134_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_13_gram7_run0 : Option (Grid 12) := box12134_13_gram7_run0Rows.map Grid.ofRows
private theorem box12134_13_gram7_run0_eq : (box12134_13_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_13_gram7_run0 := by decide +kernel

private theorem box12134_13_gram7_run : box12134_13_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_13_gram7_run0 :=
  box12134_13_gram7_run0_eq

def box12134_13_gram7 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_13_gram7_checked : box12134_13_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram7_run (by decide +kernel)

private def box12134_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram6_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7a39443b9b3a7b7949783b4a987a3a893))).map Grid.toRows)
private def box12134_13_gram8_run0 : Option (Grid 12) := box12134_13_gram8_run0Rows.map Grid.ofRows
private theorem box12134_13_gram8_run0_eq : (box12134_13_gram6_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7a39443b9b3a7b7949783b4a987a3a893)) = box12134_13_gram8_run0 := by decide +kernel

private theorem box12134_13_gram8_run : box12134_13_gram6_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7a39443b9b3a7b7949783b4a987a3a893) = box12134_13_gram8_run0 :=
  box12134_13_gram8_run0_eq

def box12134_13_gram8 : Tree 12 := .close 11 0xa04343b9b3a7a39443b9b3a7b7949783b4a987a3a893
private theorem box12134_13_gram8_checked : box12134_13_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram8_run (by decide +kernel)

def box12134_13_gram6 : Tree 12 := .split 3 0x978387a3a893 9 10 (73001715535639) box12134_13_gram7 box12134_13_gram8
private theorem box12134_13_gram6_checked : box12134_13_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram6_run box12134_13_gram6_left_eq box12134_13_gram6_right_eq box12134_13_gram7_checked box12134_13_gram8_checked

def box12134_13_gram4 : Tree 12 := .split 0 0x0 3 10 (-163640562402262) box12134_13_gram5 box12134_13_gram6
private theorem box12134_13_gram4_checked : box12134_13_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram4_run box12134_13_gram4_left_eq box12134_13_gram4_right_eq box12134_13_gram5_checked box12134_13_gram6_checked

private theorem box12134_13_gram9_run : box12134_13_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram3_right

private def box12134_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram3_right 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12134_13_gram9_left : Option (Grid 12) := box12134_13_gram9_leftRows.map Grid.ofRows
private theorem box12134_13_gram9_left_eq : splitChild? row12134Orientation.signs box12134_13_gram3_right 0 0 3 10 (-163640562402262) false = box12134_13_gram9_left := by decide +kernel

private def box12134_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram3_right 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12134_13_gram9_right : Option (Grid 12) := box12134_13_gram9_rightRows.map Grid.ofRows
private theorem box12134_13_gram9_right_eq : splitChild? row12134Orientation.signs box12134_13_gram3_right 0 0 3 10 (-163640562402262) true = box12134_13_gram9_right := by decide +kernel

private def box12134_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram9_left.bind (run row12134Orientation.signs 22 0xb1a7b794b19491749183a173817397438743847171948174978381738743b4a987a38493914343a1a873a173))).map Grid.toRows)
private def box12134_13_gram10_run0 : Option (Grid 12) := box12134_13_gram10_run0Rows.map Grid.ofRows
private theorem box12134_13_gram10_run0_eq : (box12134_13_gram9_left.bind (run row12134Orientation.signs 22 0xb1a7b794b19491749183a173817397438743847171948174978381738743b4a987a38493914343a1a873a173)) = box12134_13_gram10_run0 := by decide +kernel

private theorem box12134_13_gram10_run : box12134_13_gram9_left.bind (run row12134Orientation.signs 22 0xb1a7b794b19491749183a173817397438743847171948174978381738743b4a987a38493914343a1a873a173) = box12134_13_gram10_run0 :=
  box12134_13_gram10_run0_eq

def box12134_13_gram10 : Tree 12 := .close 22 0xb1a7b794b19491749183a173817397438743847171948174978381738743b4a987a38493914343a1a873a173
private theorem box12134_13_gram10_checked : box12134_13_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram10_run (by decide +kernel)

private theorem box12134_13_gram11_run : box12134_13_gram9_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram9_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram9_right

private def box12134_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram9_right 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram11_left : Option (Grid 12) := box12134_13_gram11_leftRows.map Grid.ofRows
private theorem box12134_13_gram11_left_eq : splitChild? row12134Orientation.signs box12134_13_gram9_right 0 0 9 10 (73001715535639) false = box12134_13_gram11_left := by decide +kernel

private def box12134_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram9_right 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram11_right : Option (Grid 12) := box12134_13_gram11_rightRows.map Grid.ofRows
private theorem box12134_13_gram11_right_eq : splitChild? row12134Orientation.signs box12134_13_gram9_right 0 0 9 10 (73001715535639) true = box12134_13_gram11_right := by decide +kernel

private def box12134_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram11_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram12_run0 : Option (Grid 12) := box12134_13_gram12_run0Rows.map Grid.ofRows
private theorem box12134_13_gram12_run0_eq : (box12134_13_gram11_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram12_run0 := by decide +kernel

private theorem box12134_13_gram12_run : box12134_13_gram11_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram12_run0 :=
  box12134_13_gram12_run0_eq

def box12134_13_gram12 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram12_checked : box12134_13_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram12_run (by decide +kernel)

private def box12134_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_13_gram13_run0 : Option (Grid 12) := box12134_13_gram13_run0Rows.map Grid.ofRows
private theorem box12134_13_gram13_run0_eq : (box12134_13_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_13_gram13_run0 := by decide +kernel

private theorem box12134_13_gram13_run : box12134_13_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_13_gram13_run0 :=
  box12134_13_gram13_run0_eq

private def box12134_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram13_run0 0 0 3 9 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram13_left : Option (Grid 12) := box12134_13_gram13_leftRows.map Grid.ofRows
private theorem box12134_13_gram13_left_eq : splitChild? row12134Orientation.signs box12134_13_gram13_run0 0 0 3 9 (95661427252294) false = box12134_13_gram13_left := by decide +kernel

private def box12134_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram13_run0 0 0 3 9 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram13_right : Option (Grid 12) := box12134_13_gram13_rightRows.map Grid.ofRows
private theorem box12134_13_gram13_right_eq : splitChild? row12134Orientation.signs box12134_13_gram13_run0 0 0 3 9 (95661427252294) true = box12134_13_gram13_right := by decide +kernel

private def box12134_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram13_left.bind (run row12134Orientation.signs 14 0x93a443b9b3a7b794a394b49343b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_13_gram14_run0 : Option (Grid 12) := box12134_13_gram14_run0Rows.map Grid.ofRows
private theorem box12134_13_gram14_run0_eq : (box12134_13_gram13_left.bind (run row12134Orientation.signs 14 0x93a443b9b3a7b794a394b49343b9b3a7b794b394978343a987a3a893)) = box12134_13_gram14_run0 := by decide +kernel

private theorem box12134_13_gram14_run : box12134_13_gram13_left.bind (run row12134Orientation.signs 14 0x93a443b9b3a7b794a394b49343b9b3a7b794b394978343a987a3a893) = box12134_13_gram14_run0 :=
  box12134_13_gram14_run0_eq

def box12134_13_gram14 : Tree 12 := .close 14 0x93a443b9b3a7b794a394b49343b9b3a7b794b394978343a987a3a893
private theorem box12134_13_gram14_checked : box12134_13_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram14_run (by decide +kernel)

private theorem box12134_13_gram15_run : box12134_13_gram13_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram13_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram13_right

private def box12134_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram13_right 0 0 3 10 (-140980850685607) false).map Grid.toRows)
private def box12134_13_gram15_left : Option (Grid 12) := box12134_13_gram15_leftRows.map Grid.ofRows
private theorem box12134_13_gram15_left_eq : splitChild? row12134Orientation.signs box12134_13_gram13_right 0 0 3 10 (-140980850685607) false = box12134_13_gram15_left := by decide +kernel

private def box12134_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram13_right 0 0 3 10 (-140980850685607) true).map Grid.toRows)
private def box12134_13_gram15_right : Option (Grid 12) := box12134_13_gram15_rightRows.map Grid.ofRows
private theorem box12134_13_gram15_right_eq : splitChild? row12134Orientation.signs box12134_13_gram13_right 0 0 3 10 (-140980850685607) true = box12134_13_gram15_right := by decide +kernel

private def box12134_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram15_left.bind (run row12134Orientation.signs 15 0x41b9b1a7b194a1949174918397bab794817484939783817343a787a3a893))).map Grid.toRows)
private def box12134_13_gram16_run0 : Option (Grid 12) := box12134_13_gram16_run0Rows.map Grid.ofRows
private theorem box12134_13_gram16_run0_eq : (box12134_13_gram15_left.bind (run row12134Orientation.signs 15 0x41b9b1a7b194a1949174918397bab794817484939783817343a787a3a893)) = box12134_13_gram16_run0 := by decide +kernel

private theorem box12134_13_gram16_run : box12134_13_gram15_left.bind (run row12134Orientation.signs 15 0x41b9b1a7b194a1949174918397bab794817484939783817343a787a3a893) = box12134_13_gram16_run0 :=
  box12134_13_gram16_run0_eq

def box12134_13_gram16 : Tree 12 := .close 15 0x41b9b1a7b194a1949174918397bab794817484939783817343a787a3a893
private theorem box12134_13_gram16_checked : box12134_13_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram16_run (by decide +kernel)

private def box12134_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram15_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893))).map Grid.toRows)
private def box12134_13_gram17_run0 : Option (Grid 12) := box12134_13_gram17_run0Rows.map Grid.ofRows
private theorem box12134_13_gram17_run0_eq : (box12134_13_gram15_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893)) = box12134_13_gram17_run0 := by decide +kernel

private theorem box12134_13_gram17_run : box12134_13_gram15_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893) = box12134_13_gram17_run0 :=
  box12134_13_gram17_run0_eq

private def box12134_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram17_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram17_left : Option (Grid 12) := box12134_13_gram17_leftRows.map Grid.ofRows
private theorem box12134_13_gram17_left_eq : splitChild? row12134Orientation.signs box12134_13_gram17_run0 0 0 9 10 (95661427252294) false = box12134_13_gram17_left := by decide +kernel

private def box12134_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram17_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram17_right : Option (Grid 12) := box12134_13_gram17_rightRows.map Grid.ofRows
private theorem box12134_13_gram17_right_eq : splitChild? row12134Orientation.signs box12134_13_gram17_run0 0 0 9 10 (95661427252294) true = box12134_13_gram17_right := by decide +kernel

private def box12134_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram17_left.bind (run row12134Orientation.signs 3 0xa39797a497a3))).map Grid.toRows)
private def box12134_13_gram18_run0 : Option (Grid 12) := box12134_13_gram18_run0Rows.map Grid.ofRows
private theorem box12134_13_gram18_run0_eq : (box12134_13_gram17_left.bind (run row12134Orientation.signs 3 0xa39797a497a3)) = box12134_13_gram18_run0 := by decide +kernel

private theorem box12134_13_gram18_run : box12134_13_gram17_left.bind (run row12134Orientation.signs 3 0xa39797a497a3) = box12134_13_gram18_run0 :=
  box12134_13_gram18_run0_eq

def box12134_13_gram18 : Tree 12 := .close 3 0xa39797a497a3
private theorem box12134_13_gram18_checked : box12134_13_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram18_run (by decide +kernel)

private def box12134_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram17_right.bind (run row12134Orientation.signs 3 0x304143b9b4a9))).map Grid.toRows)
private def box12134_13_gram19_run0 : Option (Grid 12) := box12134_13_gram19_run0Rows.map Grid.ofRows
private theorem box12134_13_gram19_run0_eq : (box12134_13_gram17_right.bind (run row12134Orientation.signs 3 0x304143b9b4a9)) = box12134_13_gram19_run0 := by decide +kernel

private theorem box12134_13_gram19_run : box12134_13_gram17_right.bind (run row12134Orientation.signs 3 0x304143b9b4a9) = box12134_13_gram19_run0 :=
  box12134_13_gram19_run0_eq

def box12134_13_gram19 : Tree 12 := .close 3 0x304143b9b4a9
private theorem box12134_13_gram19_checked : box12134_13_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram19_run (by decide +kernel)

def box12134_13_gram17 : Tree 12 := .split 5 0xb3a7b794978387a3a893 9 10 (95661427252294) box12134_13_gram18 box12134_13_gram19
private theorem box12134_13_gram17_checked : box12134_13_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram17_run box12134_13_gram17_left_eq box12134_13_gram17_right_eq box12134_13_gram18_checked box12134_13_gram19_checked

def box12134_13_gram15 : Tree 12 := .split 0 0x0 3 10 (-140980850685607) box12134_13_gram16 box12134_13_gram17
private theorem box12134_13_gram15_checked : box12134_13_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram15_run box12134_13_gram15_left_eq box12134_13_gram15_right_eq box12134_13_gram16_checked box12134_13_gram17_checked

def box12134_13_gram13 : Tree 12 := .split 1 0xb4a9 3 9 (95661427252294) box12134_13_gram14 box12134_13_gram15
private theorem box12134_13_gram13_checked : box12134_13_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram13_run box12134_13_gram13_left_eq box12134_13_gram13_right_eq box12134_13_gram14_checked box12134_13_gram15_checked

def box12134_13_gram11 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram12 box12134_13_gram13
private theorem box12134_13_gram11_checked : box12134_13_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram11_run box12134_13_gram11_left_eq box12134_13_gram11_right_eq box12134_13_gram12_checked box12134_13_gram13_checked

def box12134_13_gram9 : Tree 12 := .split 0 0x0 3 10 (-163640562402262) box12134_13_gram10 box12134_13_gram11
private theorem box12134_13_gram9_checked : box12134_13_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram9_run box12134_13_gram9_left_eq box12134_13_gram9_right_eq box12134_13_gram10_checked box12134_13_gram11_checked

def box12134_13_gram3 : Tree 12 := .split 1 0x97a4 3 9 (73001715535639) box12134_13_gram4 box12134_13_gram9
private theorem box12134_13_gram3_checked : box12134_13_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram3_run box12134_13_gram3_left_eq box12134_13_gram3_right_eq box12134_13_gram4_checked box12134_13_gram9_checked

private def box12134_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_13_gram20_run0 : Option (Grid 12) := box12134_13_gram20_run0Rows.map Grid.ofRows
private theorem box12134_13_gram20_run0_eq : (box12134_13_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_13_gram20_run0 := by decide +kernel

private theorem box12134_13_gram20_run : box12134_13_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_13_gram20_run0 :=
  box12134_13_gram20_run0_eq

private def box12134_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram20_run0 0 0 9 10 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram20_left : Option (Grid 12) := box12134_13_gram20_leftRows.map Grid.ofRows
private theorem box12134_13_gram20_left_eq : splitChild? row12134Orientation.signs box12134_13_gram20_run0 0 0 9 10 (163640562402261) false = box12134_13_gram20_left := by decide +kernel

private def box12134_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram20_run0 0 0 9 10 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram20_right : Option (Grid 12) := box12134_13_gram20_rightRows.map Grid.ofRows
private theorem box12134_13_gram20_right_eq : splitChild? row12134Orientation.signs box12134_13_gram20_run0 0 0 9 10 (163640562402261) true = box12134_13_gram20_right := by decide +kernel

private def box12134_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram20_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_13_gram21_run0 : Option (Grid 12) := box12134_13_gram21_run0Rows.map Grid.ofRows
private theorem box12134_13_gram21_run0_eq : (box12134_13_gram20_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_13_gram21_run0 := by decide +kernel

private theorem box12134_13_gram21_run : box12134_13_gram20_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_13_gram21_run0 :=
  box12134_13_gram21_run0_eq

private def box12134_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram21_run0 0 0 3 9 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram21_left : Option (Grid 12) := box12134_13_gram21_leftRows.map Grid.ofRows
private theorem box12134_13_gram21_left_eq : splitChild? row12134Orientation.signs box12134_13_gram21_run0 0 0 3 9 (73001715535639) false = box12134_13_gram21_left := by decide +kernel

private def box12134_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram21_run0 0 0 3 9 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram21_right : Option (Grid 12) := box12134_13_gram21_rightRows.map Grid.ofRows
private theorem box12134_13_gram21_right_eq : splitChild? row12134Orientation.signs box12134_13_gram21_run0 0 0 3 9 (73001715535639) true = box12134_13_gram21_right := by decide +kernel

private def box12134_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram21_left.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_13_gram22_run0 : Option (Grid 12) := box12134_13_gram22_run0Rows.map Grid.ofRows
private theorem box12134_13_gram22_run0_eq : (box12134_13_gram21_left.bind (run row12134Orientation.signs 1 0xa394)) = box12134_13_gram22_run0 := by decide +kernel

private theorem box12134_13_gram22_run : box12134_13_gram21_left.bind (run row12134Orientation.signs 1 0xa394) = box12134_13_gram22_run0 :=
  box12134_13_gram22_run0_eq

private def box12134_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram22_run0 0 0 3 10 (-150994272298333) false).map Grid.toRows)
private def box12134_13_gram22_left : Option (Grid 12) := box12134_13_gram22_leftRows.map Grid.ofRows
private theorem box12134_13_gram22_left_eq : splitChild? row12134Orientation.signs box12134_13_gram22_run0 0 0 3 10 (-150994272298333) false = box12134_13_gram22_left := by decide +kernel

private def box12134_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram22_run0 0 0 3 10 (-150994272298333) true).map Grid.toRows)
private def box12134_13_gram22_right : Option (Grid 12) := box12134_13_gram22_rightRows.map Grid.ofRows
private theorem box12134_13_gram22_right_eq : splitChild? row12134Orientation.signs box12134_13_gram22_run0 0 0 3 10 (-150994272298333) true = box12134_13_gram22_right := by decide +kernel

private def box12134_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram22_left.bind (run row12134Orientation.signs 22 0x4093907340739743704397a1903191744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173))).map Grid.toRows)
private def box12134_13_gram23_run0 : Option (Grid 12) := box12134_13_gram23_run0Rows.map Grid.ofRows
private theorem box12134_13_gram23_run0_eq : (box12134_13_gram22_left.bind (run row12134Orientation.signs 22 0x4093907340739743704397a1903191744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173)) = box12134_13_gram23_run0 := by decide +kernel

private theorem box12134_13_gram23_run : box12134_13_gram22_left.bind (run row12134Orientation.signs 22 0x4093907340739743704397a1903191744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173) = box12134_13_gram23_run0 :=
  box12134_13_gram23_run0_eq

def box12134_13_gram23 : Tree 12 := .close 22 0x4093907340739743704397a1903191744073403197ba43bab3a7b794b3949783708343a787a3a893a873a173
private theorem box12134_13_gram23_checked : box12134_13_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram23_run (by decide +kernel)

private def box12134_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram22_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893))).map Grid.toRows)
private def box12134_13_gram24_run0 : Option (Grid 12) := box12134_13_gram24_run0Rows.map Grid.ofRows
private theorem box12134_13_gram24_run0_eq : (box12134_13_gram22_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893)) = box12134_13_gram24_run0 := by decide +kernel

private theorem box12134_13_gram24_run : box12134_13_gram22_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893) = box12134_13_gram24_run0 :=
  box12134_13_gram24_run0_eq

def box12134_13_gram24 : Tree 12 := .close 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893
private theorem box12134_13_gram24_checked : box12134_13_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram24_run (by decide +kernel)

def box12134_13_gram22 : Tree 12 := .split 1 0xa394 3 10 (-150994272298333) box12134_13_gram23 box12134_13_gram24
private theorem box12134_13_gram22_checked : box12134_13_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram22_run box12134_13_gram22_left_eq box12134_13_gram22_right_eq box12134_13_gram23_checked box12134_13_gram24_checked

private def box12134_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram21_right.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_13_gram25_run0 : Option (Grid 12) := box12134_13_gram25_run0Rows.map Grid.ofRows
private theorem box12134_13_gram25_run0_eq : (box12134_13_gram21_right.bind (run row12134Orientation.signs 1 0xa394)) = box12134_13_gram25_run0 := by decide +kernel

private theorem box12134_13_gram25_run : box12134_13_gram21_right.bind (run row12134Orientation.signs 1 0xa394) = box12134_13_gram25_run0 :=
  box12134_13_gram25_run0_eq

private def box12134_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram25_run0 0 0 3 10 (-154807713452146) false).map Grid.toRows)
private def box12134_13_gram25_left : Option (Grid 12) := box12134_13_gram25_leftRows.map Grid.ofRows
private theorem box12134_13_gram25_left_eq : splitChild? row12134Orientation.signs box12134_13_gram25_run0 0 0 3 10 (-154807713452146) false = box12134_13_gram25_left := by decide +kernel

private def box12134_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram25_run0 0 0 3 10 (-154807713452146) true).map Grid.toRows)
private def box12134_13_gram25_right : Option (Grid 12) := box12134_13_gram25_rightRows.map Grid.ofRows
private theorem box12134_13_gram25_right_eq : splitChild? row12134Orientation.signs box12134_13_gram25_run0 0 0 3 10 (-154807713452146) true = box12134_13_gram25_right := by decide +kernel

private def box12134_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram25_left.bind (run row12134Orientation.signs 16 0x10b9b1a7b794b194a194917497439783874343a184a9a19487a391a3a893a873))).map Grid.toRows)
private def box12134_13_gram26_run0 : Option (Grid 12) := box12134_13_gram26_run0Rows.map Grid.ofRows
private theorem box12134_13_gram26_run0_eq : (box12134_13_gram25_left.bind (run row12134Orientation.signs 16 0x10b9b1a7b794b194a194917497439783874343a184a9a19487a391a3a893a873)) = box12134_13_gram26_run0 := by decide +kernel

private theorem box12134_13_gram26_run : box12134_13_gram25_left.bind (run row12134Orientation.signs 16 0x10b9b1a7b794b194a194917497439783874343a184a9a19487a391a3a893a873) = box12134_13_gram26_run0 :=
  box12134_13_gram26_run0_eq

def box12134_13_gram26 : Tree 12 := .close 16 0x10b9b1a7b794b194a194917497439783874343a184a9a19487a391a3a893a873
private theorem box12134_13_gram26_checked : box12134_13_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram26_run (by decide +kernel)

private def box12134_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram25_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_13_gram27_run0 : Option (Grid 12) := box12134_13_gram27_run0Rows.map Grid.ofRows
private theorem box12134_13_gram27_run0_eq : (box12134_13_gram25_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_13_gram27_run0 := by decide +kernel

private theorem box12134_13_gram27_run : box12134_13_gram25_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_13_gram27_run0 :=
  box12134_13_gram27_run0_eq

private def box12134_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram27_run0 0 0 3 9 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram27_left : Option (Grid 12) := box12134_13_gram27_leftRows.map Grid.ofRows
private theorem box12134_13_gram27_left_eq : splitChild? row12134Orientation.signs box12134_13_gram27_run0 0 0 3 9 (95661427252294) false = box12134_13_gram27_left := by decide +kernel

private def box12134_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram27_run0 0 0 3 9 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram27_right : Option (Grid 12) := box12134_13_gram27_rightRows.map Grid.ofRows
private theorem box12134_13_gram27_right_eq : splitChild? row12134Orientation.signs box12134_13_gram27_run0 0 0 3 9 (95661427252294) true = box12134_13_gram27_right := by decide +kernel

private def box12134_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram27_left.bind (run row12134Orientation.signs 25 0x43b9b4a84398b3a7b794978184718193917497ba43bab794b39497ba43bab794b39497ba43bab79497839183817387a3a893))).map Grid.toRows)
private def box12134_13_gram28_run0 : Option (Grid 12) := box12134_13_gram28_run0Rows.map Grid.ofRows
private theorem box12134_13_gram28_run0_eq : (box12134_13_gram27_left.bind (run row12134Orientation.signs 25 0x43b9b4a84398b3a7b794978184718193917497ba43bab794b39497ba43bab794b39497ba43bab79497839183817387a3a893)) = box12134_13_gram28_run0 := by decide +kernel

private theorem box12134_13_gram28_run : box12134_13_gram27_left.bind (run row12134Orientation.signs 25 0x43b9b4a84398b3a7b794978184718193917497ba43bab794b39497ba43bab794b39497ba43bab79497839183817387a3a893) = box12134_13_gram28_run0 :=
  box12134_13_gram28_run0_eq

def box12134_13_gram28 : Tree 12 := .close 25 0x43b9b4a84398b3a7b794978184718193917497ba43bab794b39497ba43bab794b39497ba43bab79497839183817387a3a893
private theorem box12134_13_gram28_checked : box12134_13_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram28_run (by decide +kernel)

private def box12134_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram27_right.bind (run row12134Orientation.signs 32 0xa07391837083817387a3a89090a3a073903191837083817387a3a89090a3a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193))).map Grid.toRows)
private def box12134_13_gram29_run0 : Option (Grid 12) := box12134_13_gram29_run0Rows.map Grid.ofRows
private theorem box12134_13_gram29_run0_eq : (box12134_13_gram27_right.bind (run row12134Orientation.signs 32 0xa07391837083817387a3a89090a3a073903191837083817387a3a89090a3a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193)) = box12134_13_gram29_run0 := by decide +kernel

private theorem box12134_13_gram29_run : box12134_13_gram27_right.bind (run row12134Orientation.signs 32 0xa07391837083817387a3a89090a3a073903191837083817387a3a89090a3a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193) = box12134_13_gram29_run0 :=
  box12134_13_gram29_run0_eq

private def box12134_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram29_run0 0 0 9 10 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram29_left : Option (Grid 12) := box12134_13_gram29_leftRows.map Grid.ofRows
private theorem box12134_13_gram29_left_eq : splitChild? row12134Orientation.signs box12134_13_gram29_run0 0 0 9 10 (140980850685605) false = box12134_13_gram29_left := by decide +kernel

private def box12134_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram29_run0 0 0 9 10 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram29_right : Option (Grid 12) := box12134_13_gram29_rightRows.map Grid.ofRows
private theorem box12134_13_gram29_right_eq : splitChild? row12134Orientation.signs box12134_13_gram29_run0 0 0 9 10 (140980850685605) true = box12134_13_gram29_right := by decide +kernel

private def box12134_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram29_left.bind (run row12134Orientation.signs 9 0x943143b9b3a7b7949174978397ba43bab4a9))).map Grid.toRows)
private def box12134_13_gram30_run0 : Option (Grid 12) := box12134_13_gram30_run0Rows.map Grid.ofRows
private theorem box12134_13_gram30_run0_eq : (box12134_13_gram29_left.bind (run row12134Orientation.signs 9 0x943143b9b3a7b7949174978397ba43bab4a9)) = box12134_13_gram30_run0 := by decide +kernel

private theorem box12134_13_gram30_run : box12134_13_gram29_left.bind (run row12134Orientation.signs 9 0x943143b9b3a7b7949174978397ba43bab4a9) = box12134_13_gram30_run0 :=
  box12134_13_gram30_run0_eq

def box12134_13_gram30 : Tree 12 := .close 9 0x943143b9b3a7b7949174978397ba43bab4a9
private theorem box12134_13_gram30_checked : box12134_13_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram30_run (by decide +kernel)

private def box12134_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram29_right.bind (run row12134Orientation.signs 16 0x80748793849374937093978397a187a190314031a89043bab4a991a4a19490a3))).map Grid.toRows)
private def box12134_13_gram31_run0 : Option (Grid 12) := box12134_13_gram31_run0Rows.map Grid.ofRows
private theorem box12134_13_gram31_run0_eq : (box12134_13_gram29_right.bind (run row12134Orientation.signs 16 0x80748793849374937093978397a187a190314031a89043bab4a991a4a19490a3)) = box12134_13_gram31_run0 := by decide +kernel

private theorem box12134_13_gram31_run : box12134_13_gram29_right.bind (run row12134Orientation.signs 16 0x80748793849374937093978397a187a190314031a89043bab4a991a4a19490a3) = box12134_13_gram31_run0 :=
  box12134_13_gram31_run0_eq

def box12134_13_gram31 : Tree 12 := .close 16 0x80748793849374937093978397a187a190314031a89043bab4a991a4a19490a3
private theorem box12134_13_gram31_checked : box12134_13_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram31_run (by decide +kernel)

def box12134_13_gram29 : Tree 12 := .split 32 0xa07391837083817387a3a89090a3a073903191837083817387a3a89090a3a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193 9 10 (140980850685605) box12134_13_gram30 box12134_13_gram31
private theorem box12134_13_gram29_checked : box12134_13_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram29_run box12134_13_gram29_left_eq box12134_13_gram29_right_eq box12134_13_gram30_checked box12134_13_gram31_checked

def box12134_13_gram27 : Tree 12 := .split 1 0xb3a7 3 9 (95661427252294) box12134_13_gram28 box12134_13_gram29
private theorem box12134_13_gram27_checked : box12134_13_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram27_run box12134_13_gram27_left_eq box12134_13_gram27_right_eq box12134_13_gram28_checked box12134_13_gram29_checked

def box12134_13_gram25 : Tree 12 := .split 1 0xa394 3 10 (-154807713452146) box12134_13_gram26 box12134_13_gram27
private theorem box12134_13_gram25_checked : box12134_13_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram25_run box12134_13_gram25_left_eq box12134_13_gram25_right_eq box12134_13_gram26_checked box12134_13_gram27_checked

def box12134_13_gram21 : Tree 12 := .split 2 0x97bab4a9 3 9 (73001715535639) box12134_13_gram22 box12134_13_gram25
private theorem box12134_13_gram21_checked : box12134_13_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram21_run box12134_13_gram21_left_eq box12134_13_gram21_right_eq box12134_13_gram22_checked box12134_13_gram25_checked

private def box12134_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram20_right.bind (run row12134Orientation.signs 32 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193a083513292314031213097ba43ba75a995a853a8b3a7a38797a5a895b4953295b76575b45194917487a3508397ba95ba54ba54b9b4a953a997a595a491a4a894))).map Grid.toRows)
private def box12134_13_gram32_run0 : Option (Grid 12) := box12134_13_gram32_run0Rows.map Grid.ofRows
private theorem box12134_13_gram32_run0_eq : (box12134_13_gram20_right.bind (run row12134Orientation.signs 32 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193a083513292314031213097ba43ba75a995a853a8b3a7a38797a5a895b4953295b76575b45194917487a3508397ba95ba54ba54b9b4a953a997a595a491a4a894)) = box12134_13_gram32_run0 := by decide +kernel

private def box12134_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram32_run0.bind (run row12134Orientation.signs 32 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193))).map Grid.toRows)
private def box12134_13_gram32_run32 : Option (Grid 12) := box12134_13_gram32_run32Rows.map Grid.ofRows
private theorem box12134_13_gram32_run32_eq : (box12134_13_gram32_run0.bind (run row12134Orientation.signs 32 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193)) = box12134_13_gram32_run32 := by decide +kernel

private def box12134_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram32_run32.bind (run row12134Orientation.signs 7 0x10b3b062b352b231213053a8b3a7))).map Grid.toRows)
private def box12134_13_gram32_run64 : Option (Grid 12) := box12134_13_gram32_run64Rows.map Grid.ofRows
private theorem box12134_13_gram32_run64_eq : (box12134_13_gram32_run32.bind (run row12134Orientation.signs 7 0x10b3b062b352b231213053a8b3a7)) = box12134_13_gram32_run64 := by decide +kernel

private theorem box12134_13_gram32_run : box12134_13_gram20_right.bind (run row12134Orientation.signs 71 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193a083513292314031213097ba43ba75a995a853a8b3a7a38797a5a895b4953295b76575b45194917487a3508397ba95ba54ba54b9b4a953a997a595a491a4a894) = box12134_13_gram32_run64 :=
  run_from_eq row12134Orientation.signs 32 39 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193a083513292314031213097ba43ba75a995a853a8b3a7a38797a5a895b4953295b76575b45194917487a3508397ba95ba54ba54b9b4a953a997a595a491a4a894 box12134_13_gram32_run0_eq (run_from_eq row12134Orientation.signs 32 7 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193 box12134_13_gram32_run32_eq (box12134_13_gram32_run64_eq))

def box12134_13_gram32 : Tree 12 := .close 71 0x10b3b062b352b231213053a8b3a7a387a8953295b19560959085b7659174b05487a3b1a35132b3a192319031213097ba75a997a895a853a8b3a7a387a8953295b195b765b0a4b194917487a35193a083513292314031213097ba43ba75a995a853a8b3a7a38797a5a895b4953295b76575b45194917487a3508397ba95ba54ba54b9b4a953a997a595a491a4a894
private theorem box12134_13_gram32_checked : box12134_13_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram32_run (by decide +kernel)

def box12134_13_gram20 : Tree 12 := .split 1 0x91a4 9 10 (163640562402261) box12134_13_gram21 box12134_13_gram32
private theorem box12134_13_gram20_checked : box12134_13_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram20_run box12134_13_gram20_left_eq box12134_13_gram20_right_eq box12134_13_gram21_checked box12134_13_gram32_checked

def box12134_13_gram2 : Tree 12 := .split 1 0xa173 9 10 (118321138968950) box12134_13_gram3 box12134_13_gram20
theorem box12134_13_gram2_checked : box12134_13_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram2_run box12134_13_gram2_left_eq box12134_13_gram2_right_eq box12134_13_gram3_checked box12134_13_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
