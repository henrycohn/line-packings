module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

/-! # Gram checks for row 12134 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram1_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_2_gram2_run0 : Option (Grid 12) := box12134_2_gram2_run0Rows.map Grid.ofRows
private theorem box12134_2_gram2_run0_eq : (box12134_2_gram1_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_2_gram2_run0 := by decide +kernel

private theorem box12134_2_gram2_run : box12134_2_gram1_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_2_gram2_run0 :=
  box12134_2_gram2_run0_eq

private def box12134_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram2_run0 0 0 9 10 (110324860391599) false).map Grid.toRows)
private def box12134_2_gram2_left : Option (Grid 12) := box12134_2_gram2_leftRows.map Grid.ofRows
private theorem box12134_2_gram2_left_eq : splitChild? row12134Orientation.signs box12134_2_gram2_run0 0 0 9 10 (110324860391599) false = box12134_2_gram2_left := by decide +kernel

private def box12134_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram2_run0 0 0 9 10 (110324860391599) true).map Grid.toRows)
private def box12134_2_gram2_right : Option (Grid 12) := box12134_2_gram2_rightRows.map Grid.ofRows
private theorem box12134_2_gram2_right_eq : splitChild? row12134Orientation.signs box12134_2_gram2_run0 0 0 9 10 (110324860391599) true = box12134_2_gram2_right := by decide +kernel

private def box12134_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_2_gram3_run0 : Option (Grid 12) := box12134_2_gram3_run0Rows.map Grid.ofRows
private theorem box12134_2_gram3_run0_eq : (box12134_2_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_2_gram3_run0 := by decide +kernel

private theorem box12134_2_gram3_run : box12134_2_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_2_gram3_run0 :=
  box12134_2_gram3_run0_eq

private def box12134_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram3_run0 0 0 3 9 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram3_left : Option (Grid 12) := box12134_2_gram3_leftRows.map Grid.ofRows
private theorem box12134_2_gram3_left_eq : splitChild? row12134Orientation.signs box12134_2_gram3_run0 0 0 3 9 (63039195157742) false = box12134_2_gram3_left := by decide +kernel

private def box12134_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram3_run0 0 0 3 9 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram3_right : Option (Grid 12) := box12134_2_gram3_rightRows.map Grid.ofRows
private theorem box12134_2_gram3_right_eq : splitChild? row12134Orientation.signs box12134_2_gram3_run0 0 0 3 9 (63039195157742) true = box12134_2_gram3_right := by decide +kernel

private theorem box12134_2_gram4_run : box12134_2_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram3_left

private def box12134_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram3_left 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box12134_2_gram4_left : Option (Grid 12) := box12134_2_gram4_leftRows.map Grid.ofRows
private theorem box12134_2_gram4_left_eq : splitChild? row12134Orientation.signs box12134_2_gram3_left 0 0 3 10 (-157610525625456) false = box12134_2_gram4_left := by decide +kernel

private def box12134_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram3_left 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box12134_2_gram4_right : Option (Grid 12) := box12134_2_gram4_rightRows.map Grid.ofRows
private theorem box12134_2_gram4_right_eq : splitChild? row12134Orientation.signs box12134_2_gram3_left 0 0 3 10 (-157610525625456) true = box12134_2_gram4_right := by decide +kernel

private def box12134_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram4_left.bind (run row12134Orientation.signs 15 0x31bab3a7b1a7b794b194a194917497839143b4a943a791a487a3a873a173))).map Grid.toRows)
private def box12134_2_gram5_run0 : Option (Grid 12) := box12134_2_gram5_run0Rows.map Grid.ofRows
private theorem box12134_2_gram5_run0_eq : (box12134_2_gram4_left.bind (run row12134Orientation.signs 15 0x31bab3a7b1a7b794b194a194917497839143b4a943a791a487a3a873a173)) = box12134_2_gram5_run0 := by decide +kernel

private theorem box12134_2_gram5_run : box12134_2_gram4_left.bind (run row12134Orientation.signs 15 0x31bab3a7b1a7b794b194a194917497839143b4a943a791a487a3a873a173) = box12134_2_gram5_run0 :=
  box12134_2_gram5_run0_eq

def box12134_2_gram5 : Tree 12 := .close 15 0x31bab3a7b1a7b794b194a194917497839143b4a943a791a487a3a873a173
private theorem box12134_2_gram5_checked : box12134_2_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram5_run (by decide +kernel)

private def box12134_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_2_gram6_run0 : Option (Grid 12) := box12134_2_gram6_run0Rows.map Grid.ofRows
private theorem box12134_2_gram6_run0_eq : (box12134_2_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_2_gram6_run0 := by decide +kernel

private theorem box12134_2_gram6_run : box12134_2_gram4_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_2_gram6_run0 :=
  box12134_2_gram6_run0_eq

private def box12134_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram6_run0 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram6_left : Option (Grid 12) := box12134_2_gram6_leftRows.map Grid.ofRows
private theorem box12134_2_gram6_left_eq : splitChild? row12134Orientation.signs box12134_2_gram6_run0 0 0 9 10 (63039195157742) false = box12134_2_gram6_left := by decide +kernel

private def box12134_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram6_run0 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram6_right : Option (Grid 12) := box12134_2_gram6_rightRows.map Grid.ofRows
private theorem box12134_2_gram6_right_eq : splitChild? row12134Orientation.signs box12134_2_gram6_run0 0 0 9 10 (63039195157742) true = box12134_2_gram6_right := by decide +kernel

private def box12134_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_2_gram7_run0 : Option (Grid 12) := box12134_2_gram7_run0Rows.map Grid.ofRows
private theorem box12134_2_gram7_run0_eq : (box12134_2_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_2_gram7_run0 := by decide +kernel

private theorem box12134_2_gram7_run : box12134_2_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_2_gram7_run0 :=
  box12134_2_gram7_run0_eq

def box12134_2_gram7 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_2_gram7_checked : box12134_2_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram7_run (by decide +kernel)

private def box12134_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram6_right.bind (run row12134Orientation.signs 9 0x43b943a9b3a793a7b7949783b4a987a3a893))).map Grid.toRows)
private def box12134_2_gram8_run0 : Option (Grid 12) := box12134_2_gram8_run0Rows.map Grid.ofRows
private theorem box12134_2_gram8_run0_eq : (box12134_2_gram6_right.bind (run row12134Orientation.signs 9 0x43b943a9b3a793a7b7949783b4a987a3a893)) = box12134_2_gram8_run0 := by decide +kernel

private theorem box12134_2_gram8_run : box12134_2_gram6_right.bind (run row12134Orientation.signs 9 0x43b943a9b3a793a7b7949783b4a987a3a893) = box12134_2_gram8_run0 :=
  box12134_2_gram8_run0_eq

def box12134_2_gram8 : Tree 12 := .close 9 0x43b943a9b3a793a7b7949783b4a987a3a893
private theorem box12134_2_gram8_checked : box12134_2_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram8_run (by decide +kernel)

def box12134_2_gram6 : Tree 12 := .split 2 0x978387a3 9 10 (63039195157742) box12134_2_gram7 box12134_2_gram8
private theorem box12134_2_gram6_checked : box12134_2_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram6_run box12134_2_gram6_left_eq box12134_2_gram6_right_eq box12134_2_gram7_checked box12134_2_gram8_checked

def box12134_2_gram4 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box12134_2_gram5 box12134_2_gram6
private theorem box12134_2_gram4_checked : box12134_2_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram4_run box12134_2_gram4_left_eq box12134_2_gram4_right_eq box12134_2_gram5_checked box12134_2_gram6_checked

private theorem box12134_2_gram9_run : box12134_2_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram3_right

private def box12134_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram3_right 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box12134_2_gram9_left : Option (Grid 12) := box12134_2_gram9_leftRows.map Grid.ofRows
private theorem box12134_2_gram9_left_eq : splitChild? row12134Orientation.signs box12134_2_gram3_right 0 0 3 10 (-157610525625456) false = box12134_2_gram9_left := by decide +kernel

private def box12134_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram3_right 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box12134_2_gram9_right : Option (Grid 12) := box12134_2_gram9_rightRows.map Grid.ofRows
private theorem box12134_2_gram9_right_eq : splitChild? row12134Orientation.signs box12134_2_gram3_right 0 0 3 10 (-157610525625456) true = box12134_2_gram9_right := by decide +kernel

private def box12134_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram9_left.bind (run row12134Orientation.signs 10 0x974191a7a97497838743849343a787a3a873a173))).map Grid.toRows)
private def box12134_2_gram10_run0 : Option (Grid 12) := box12134_2_gram10_run0Rows.map Grid.ofRows
private theorem box12134_2_gram10_run0_eq : (box12134_2_gram9_left.bind (run row12134Orientation.signs 10 0x974191a7a97497838743849343a787a3a873a173)) = box12134_2_gram10_run0 := by decide +kernel

private theorem box12134_2_gram10_run : box12134_2_gram9_left.bind (run row12134Orientation.signs 10 0x974191a7a97497838743849343a787a3a873a173) = box12134_2_gram10_run0 :=
  box12134_2_gram10_run0_eq

def box12134_2_gram10 : Tree 12 := .close 10 0x974191a7a97497838743849343a787a3a873a173
private theorem box12134_2_gram10_checked : box12134_2_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram10_run (by decide +kernel)

private def box12134_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3))).map Grid.toRows)
private def box12134_2_gram11_run0 : Option (Grid 12) := box12134_2_gram11_run0Rows.map Grid.ofRows
private theorem box12134_2_gram11_run0_eq : (box12134_2_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3)) = box12134_2_gram11_run0 := by decide +kernel

private theorem box12134_2_gram11_run : box12134_2_gram9_right.bind (run row12134Orientation.signs 2 0x978387a3) = box12134_2_gram11_run0 :=
  box12134_2_gram11_run0_eq

private def box12134_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram11_run0 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram11_left : Option (Grid 12) := box12134_2_gram11_leftRows.map Grid.ofRows
private theorem box12134_2_gram11_left_eq : splitChild? row12134Orientation.signs box12134_2_gram11_run0 0 0 9 10 (63039195157742) false = box12134_2_gram11_left := by decide +kernel

private def box12134_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram11_run0 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram11_right : Option (Grid 12) := box12134_2_gram11_rightRows.map Grid.ofRows
private theorem box12134_2_gram11_right_eq : splitChild? row12134Orientation.signs box12134_2_gram11_run0 0 0 9 10 (63039195157742) true = box12134_2_gram11_right := by decide +kernel

private def box12134_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram11_left.bind (run row12134Orientation.signs 4 0xa97393a7a39797a4))).map Grid.toRows)
private def box12134_2_gram12_run0 : Option (Grid 12) := box12134_2_gram12_run0Rows.map Grid.ofRows
private theorem box12134_2_gram12_run0_eq : (box12134_2_gram11_left.bind (run row12134Orientation.signs 4 0xa97393a7a39797a4)) = box12134_2_gram12_run0 := by decide +kernel

private theorem box12134_2_gram12_run : box12134_2_gram11_left.bind (run row12134Orientation.signs 4 0xa97393a7a39797a4) = box12134_2_gram12_run0 :=
  box12134_2_gram12_run0_eq

def box12134_2_gram12 : Tree 12 := .close 4 0xa97393a7a39797a4
private theorem box12134_2_gram12_checked : box12134_2_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram12_run (by decide +kernel)

private def box12134_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_2_gram13_run0 : Option (Grid 12) := box12134_2_gram13_run0Rows.map Grid.ofRows
private theorem box12134_2_gram13_run0_eq : (box12134_2_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_2_gram13_run0 := by decide +kernel

private theorem box12134_2_gram13_run : box12134_2_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_2_gram13_run0 :=
  box12134_2_gram13_run0_eq

private def box12134_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram13_run0 0 0 3 9 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram13_left : Option (Grid 12) := box12134_2_gram13_leftRows.map Grid.ofRows
private theorem box12134_2_gram13_left_eq : splitChild? row12134Orientation.signs box12134_2_gram13_run0 0 0 3 9 (86682027774670) false = box12134_2_gram13_left := by decide +kernel

private def box12134_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram13_run0 0 0 3 9 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram13_right : Option (Grid 12) := box12134_2_gram13_rightRows.map Grid.ofRows
private theorem box12134_2_gram13_right_eq : splitChild? row12134Orientation.signs box12134_2_gram13_run0 0 0 3 9 (86682027774670) true = box12134_2_gram13_right := by decide +kernel

private def box12134_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram13_left.bind (run row12134Orientation.signs 15 0x43baa3b943b9b3a7b794b394978343b943a9b3a7b794b39487a3a8939783))).map Grid.toRows)
private def box12134_2_gram14_run0 : Option (Grid 12) := box12134_2_gram14_run0Rows.map Grid.ofRows
private theorem box12134_2_gram14_run0_eq : (box12134_2_gram13_left.bind (run row12134Orientation.signs 15 0x43baa3b943b9b3a7b794b394978343b943a9b3a7b794b39487a3a8939783)) = box12134_2_gram14_run0 := by decide +kernel

private theorem box12134_2_gram14_run : box12134_2_gram13_left.bind (run row12134Orientation.signs 15 0x43baa3b943b9b3a7b794b394978343b943a9b3a7b794b39487a3a8939783) = box12134_2_gram14_run0 :=
  box12134_2_gram14_run0_eq

def box12134_2_gram14 : Tree 12 := .close 15 0x43baa3b943b9b3a7b794b394978343b943a9b3a7b794b39487a3a8939783
private theorem box12134_2_gram14_checked : box12134_2_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram14_run (by decide +kernel)

private def box12134_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram13_right.bind (run row12134Orientation.signs 7 0x97bab794b394978343a987a3a893))).map Grid.toRows)
private def box12134_2_gram15_run0 : Option (Grid 12) := box12134_2_gram15_run0Rows.map Grid.ofRows
private theorem box12134_2_gram15_run0_eq : (box12134_2_gram13_right.bind (run row12134Orientation.signs 7 0x97bab794b394978343a987a3a893)) = box12134_2_gram15_run0 := by decide +kernel

private theorem box12134_2_gram15_run : box12134_2_gram13_right.bind (run row12134Orientation.signs 7 0x97bab794b394978343a987a3a893) = box12134_2_gram15_run0 :=
  box12134_2_gram15_run0_eq

private def box12134_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram15_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box12134_2_gram15_left : Option (Grid 12) := box12134_2_gram15_leftRows.map Grid.ofRows
private theorem box12134_2_gram15_left_eq : splitChild? row12134Orientation.signs box12134_2_gram15_run0 0 0 3 10 (-133967693008528) false = box12134_2_gram15_left := by decide +kernel

private def box12134_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram15_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box12134_2_gram15_right : Option (Grid 12) := box12134_2_gram15_rightRows.map Grid.ofRows
private theorem box12134_2_gram15_right_eq : splitChild? row12134Orientation.signs box12134_2_gram15_run0 0 0 3 10 (-133967693008528) true = box12134_2_gram15_right := by decide +kernel

private def box12134_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram15_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893))).map Grid.toRows)
private def box12134_2_gram16_run0 : Option (Grid 12) := box12134_2_gram16_run0Rows.map Grid.ofRows
private theorem box12134_2_gram16_run0_eq : (box12134_2_gram15_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893)) = box12134_2_gram16_run0 := by decide +kernel

private theorem box12134_2_gram16_run : box12134_2_gram15_left.bind (run row12134Orientation.signs 7 0x917497a397839183817387a3a893) = box12134_2_gram16_run0 :=
  box12134_2_gram16_run0_eq

def box12134_2_gram16 : Tree 12 := .close 7 0x917497a397839183817387a3a893
private theorem box12134_2_gram16_checked : box12134_2_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram16_run (by decide +kernel)

private def box12134_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram15_right.bind (run row12134Orientation.signs 8 0x807470a38493a043403143b9b3a7a073))).map Grid.toRows)
private def box12134_2_gram17_run0 : Option (Grid 12) := box12134_2_gram17_run0Rows.map Grid.ofRows
private theorem box12134_2_gram17_run0_eq : (box12134_2_gram15_right.bind (run row12134Orientation.signs 8 0x807470a38493a043403143b9b3a7a073)) = box12134_2_gram17_run0 := by decide +kernel

private theorem box12134_2_gram17_run : box12134_2_gram15_right.bind (run row12134Orientation.signs 8 0x807470a38493a043403143b9b3a7a073) = box12134_2_gram17_run0 :=
  box12134_2_gram17_run0_eq

def box12134_2_gram17 : Tree 12 := .close 8 0x807470a38493a043403143b9b3a7a073
private theorem box12134_2_gram17_checked : box12134_2_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram17_run (by decide +kernel)

def box12134_2_gram15 : Tree 12 := .split 7 0x97bab794b394978343a987a3a893 3 10 (-133967693008528) box12134_2_gram16 box12134_2_gram17
private theorem box12134_2_gram15_checked : box12134_2_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram15_run box12134_2_gram15_left_eq box12134_2_gram15_right_eq box12134_2_gram16_checked box12134_2_gram17_checked

def box12134_2_gram13 : Tree 12 := .split 1 0xb4a9 3 9 (86682027774670) box12134_2_gram14 box12134_2_gram15
private theorem box12134_2_gram13_checked : box12134_2_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram13_run box12134_2_gram13_left_eq box12134_2_gram13_right_eq box12134_2_gram14_checked box12134_2_gram15_checked

def box12134_2_gram11 : Tree 12 := .split 2 0x978387a3 9 10 (63039195157742) box12134_2_gram12 box12134_2_gram13
private theorem box12134_2_gram11_checked : box12134_2_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram11_run box12134_2_gram11_left_eq box12134_2_gram11_right_eq box12134_2_gram12_checked box12134_2_gram13_checked

def box12134_2_gram9 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box12134_2_gram10 box12134_2_gram11
private theorem box12134_2_gram9_checked : box12134_2_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram9_run box12134_2_gram9_left_eq box12134_2_gram9_right_eq box12134_2_gram10_checked box12134_2_gram11_checked

def box12134_2_gram3 : Tree 12 := .split 1 0x97a4 3 9 (63039195157742) box12134_2_gram4 box12134_2_gram9
private theorem box12134_2_gram3_checked : box12134_2_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram3_run box12134_2_gram3_left_eq box12134_2_gram3_right_eq box12134_2_gram4_checked box12134_2_gram9_checked

private def box12134_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_2_gram18_run0 : Option (Grid 12) := box12134_2_gram18_run0Rows.map Grid.ofRows
private theorem box12134_2_gram18_run0_eq : (box12134_2_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_2_gram18_run0 := by decide +kernel

private theorem box12134_2_gram18_run : box12134_2_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_2_gram18_run0 :=
  box12134_2_gram18_run0_eq

private def box12134_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram18_run0 0 0 3 9 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram18_left : Option (Grid 12) := box12134_2_gram18_leftRows.map Grid.ofRows
private theorem box12134_2_gram18_left_eq : splitChild? row12134Orientation.signs box12134_2_gram18_run0 0 0 3 9 (63039195157742) false = box12134_2_gram18_left := by decide +kernel

private def box12134_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram18_run0 0 0 3 9 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram18_right : Option (Grid 12) := box12134_2_gram18_rightRows.map Grid.ofRows
private theorem box12134_2_gram18_right_eq : splitChild? row12134Orientation.signs box12134_2_gram18_run0 0 0 3 9 (63039195157742) true = box12134_2_gram18_right := by decide +kernel

private theorem box12134_2_gram19_run : box12134_2_gram18_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram18_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram18_left

private def box12134_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram18_left 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box12134_2_gram19_left : Option (Grid 12) := box12134_2_gram19_leftRows.map Grid.ofRows
private theorem box12134_2_gram19_left_eq : splitChild? row12134Orientation.signs box12134_2_gram18_left 0 0 3 10 (-157610525625456) false = box12134_2_gram19_left := by decide +kernel

private def box12134_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram18_left 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box12134_2_gram19_right : Option (Grid 12) := box12134_2_gram19_rightRows.map Grid.ofRows
private theorem box12134_2_gram19_right_eq : splitChild? row12134Orientation.signs box12134_2_gram18_left 0 0 3 10 (-157610525625456) true = box12134_2_gram19_right := by decide +kernel

private def box12134_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram19_left.bind (run row12134Orientation.signs 9 0x9743978387a3a873a894a394849343a7a173))).map Grid.toRows)
private def box12134_2_gram20_run0 : Option (Grid 12) := box12134_2_gram20_run0Rows.map Grid.ofRows
private theorem box12134_2_gram20_run0_eq : (box12134_2_gram19_left.bind (run row12134Orientation.signs 9 0x9743978387a3a873a894a394849343a7a173)) = box12134_2_gram20_run0 := by decide +kernel

private theorem box12134_2_gram20_run : box12134_2_gram19_left.bind (run row12134Orientation.signs 9 0x9743978387a3a873a894a394849343a7a173) = box12134_2_gram20_run0 :=
  box12134_2_gram20_run0_eq

private def box12134_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram20_run0 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram20_left : Option (Grid 12) := box12134_2_gram20_leftRows.map Grid.ofRows
private theorem box12134_2_gram20_left_eq : splitChild? row12134Orientation.signs box12134_2_gram20_run0 0 0 9 10 (157610525625455) false = box12134_2_gram20_left := by decide +kernel

private def box12134_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram20_run0 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram20_right : Option (Grid 12) := box12134_2_gram20_rightRows.map Grid.ofRows
private theorem box12134_2_gram20_right_eq : splitChild? row12134Orientation.signs box12134_2_gram20_run0 0 0 9 10 (157610525625455) true = box12134_2_gram20_right := by decide +kernel

private def box12134_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram20_left.bind (run row12134Orientation.signs 8 0xa197a19471949174974197ba91a797a4))).map Grid.toRows)
private def box12134_2_gram21_run0 : Option (Grid 12) := box12134_2_gram21_run0Rows.map Grid.ofRows
private theorem box12134_2_gram21_run0_eq : (box12134_2_gram20_left.bind (run row12134Orientation.signs 8 0xa197a19471949174974197ba91a797a4)) = box12134_2_gram21_run0 := by decide +kernel

private theorem box12134_2_gram21_run : box12134_2_gram20_left.bind (run row12134Orientation.signs 8 0xa197a19471949174974197ba91a797a4) = box12134_2_gram21_run0 :=
  box12134_2_gram21_run0_eq

def box12134_2_gram21 : Tree 12 := .close 8 0xa197a19471949174974197ba91a797a4
private theorem box12134_2_gram21_checked : box12134_2_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram21_run (by decide +kernel)

private def box12134_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram20_right.bind (run row12134Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12134_2_gram22_run0 : Option (Grid 12) := box12134_2_gram22_run0Rows.map Grid.ofRows
private theorem box12134_2_gram22_run0_eq : (box12134_2_gram20_right.bind (run row12134Orientation.signs 1 0xa098)) = box12134_2_gram22_run0 := by decide +kernel

private theorem box12134_2_gram22_run : box12134_2_gram20_right.bind (run row12134Orientation.signs 1 0xa098) = box12134_2_gram22_run0 :=
  box12134_2_gram22_run0_eq

def box12134_2_gram22 : Tree 12 := .close 1 0xa098
private theorem box12134_2_gram22_checked : box12134_2_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram22_run (by decide +kernel)

def box12134_2_gram20 : Tree 12 := .split 9 0x9743978387a3a873a894a394849343a7a173 9 10 (157610525625455) box12134_2_gram21 box12134_2_gram22
private theorem box12134_2_gram20_checked : box12134_2_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram20_run box12134_2_gram20_left_eq box12134_2_gram20_right_eq box12134_2_gram21_checked box12134_2_gram22_checked

private theorem box12134_2_gram23_run : box12134_2_gram19_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram19_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram19_right

private def box12134_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram19_right 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram23_left : Option (Grid 12) := box12134_2_gram23_leftRows.map Grid.ofRows
private theorem box12134_2_gram23_left_eq : splitChild? row12134Orientation.signs box12134_2_gram19_right 0 0 9 10 (157610525625455) false = box12134_2_gram23_left := by decide +kernel

private def box12134_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram19_right 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram23_right : Option (Grid 12) := box12134_2_gram23_rightRows.map Grid.ofRows
private theorem box12134_2_gram23_right_eq : splitChild? row12134Orientation.signs box12134_2_gram19_right 0 0 9 10 (157610525625455) true = box12134_2_gram23_right := by decide +kernel

private def box12134_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram23_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_2_gram24_run0 : Option (Grid 12) := box12134_2_gram24_run0Rows.map Grid.ofRows
private theorem box12134_2_gram24_run0_eq : (box12134_2_gram23_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_2_gram24_run0 := by decide +kernel

private theorem box12134_2_gram24_run : box12134_2_gram23_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_2_gram24_run0 :=
  box12134_2_gram24_run0_eq

private def box12134_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram24_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box12134_2_gram24_left : Option (Grid 12) := box12134_2_gram24_leftRows.map Grid.ofRows
private theorem box12134_2_gram24_left_eq : splitChild? row12134Orientation.signs box12134_2_gram24_run0 0 0 3 10 (-133967693008528) false = box12134_2_gram24_left := by decide +kernel

private def box12134_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram24_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box12134_2_gram24_right : Option (Grid 12) := box12134_2_gram24_rightRows.map Grid.ofRows
private theorem box12134_2_gram24_right_eq : splitChild? row12134Orientation.signs box12134_2_gram24_run0 0 0 3 10 (-133967693008528) true = box12134_2_gram24_right := by decide +kernel

private def box12134_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram24_left.bind (run row12134Orientation.signs 19 0xa197a1949174a973974193a791a797a3974343ba93a7b3949783b3a743a787a3a893a873a173))).map Grid.toRows)
private def box12134_2_gram25_run0 : Option (Grid 12) := box12134_2_gram25_run0Rows.map Grid.ofRows
private theorem box12134_2_gram25_run0_eq : (box12134_2_gram24_left.bind (run row12134Orientation.signs 19 0xa197a1949174a973974193a791a797a3974343ba93a7b3949783b3a743a787a3a893a873a173)) = box12134_2_gram25_run0 := by decide +kernel

private theorem box12134_2_gram25_run : box12134_2_gram24_left.bind (run row12134Orientation.signs 19 0xa197a1949174a973974193a791a797a3974343ba93a7b3949783b3a743a787a3a893a873a173) = box12134_2_gram25_run0 :=
  box12134_2_gram25_run0_eq

def box12134_2_gram25 : Tree 12 := .close 19 0xa197a1949174a973974193a791a797a3974343ba93a7b3949783b3a743a787a3a893a873a173
private theorem box12134_2_gram25_checked : box12134_2_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram25_run (by decide +kernel)

private def box12134_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram24_right.bind (run row12134Orientation.signs 14 0xa3b9b3a9b394a97343ba93a7b39497a393a7978343bab3a787a3a893))).map Grid.toRows)
private def box12134_2_gram26_run0 : Option (Grid 12) := box12134_2_gram26_run0Rows.map Grid.ofRows
private theorem box12134_2_gram26_run0_eq : (box12134_2_gram24_right.bind (run row12134Orientation.signs 14 0xa3b9b3a9b394a97343ba93a7b39497a393a7978343bab3a787a3a893)) = box12134_2_gram26_run0 := by decide +kernel

private theorem box12134_2_gram26_run : box12134_2_gram24_right.bind (run row12134Orientation.signs 14 0xa3b9b3a9b394a97343ba93a7b39497a393a7978343bab3a787a3a893) = box12134_2_gram26_run0 :=
  box12134_2_gram26_run0_eq

def box12134_2_gram26 : Tree 12 := .close 14 0xa3b9b3a9b394a97343ba93a7b39497a393a7978343bab3a787a3a893
private theorem box12134_2_gram26_checked : box12134_2_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram26_run (by decide +kernel)

def box12134_2_gram24 : Tree 12 := .split 2 0x97bab4a9 3 10 (-133967693008528) box12134_2_gram25 box12134_2_gram26
private theorem box12134_2_gram24_checked : box12134_2_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram24_run box12134_2_gram24_left_eq box12134_2_gram24_right_eq box12134_2_gram25_checked box12134_2_gram26_checked

private def box12134_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram23_right.bind (run row12134Orientation.signs 32 0xb3a7b395b75475a3b493b3a0958053b9b398b3a7b895b495b095b754b0549031403143ba54b95098b3a79580b0a4917475a390a3a093a0739031403197ba5398b495b76575b491749783708397ba95ba54ba54b9b4a991a487a3a893))).map Grid.toRows)
private def box12134_2_gram27_run0 : Option (Grid 12) := box12134_2_gram27_run0Rows.map Grid.ofRows
private theorem box12134_2_gram27_run0_eq : (box12134_2_gram23_right.bind (run row12134Orientation.signs 32 0xb3a7b395b75475a3b493b3a0958053b9b398b3a7b895b495b095b754b0549031403143ba54b95098b3a79580b0a4917475a390a3a093a0739031403197ba5398b495b76575b491749783708397ba95ba54ba54b9b4a991a487a3a893)) = box12134_2_gram27_run0 := by decide +kernel

private def box12134_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram27_run0.bind (run row12134Orientation.signs 14 0xb3a7b395b75475a3b493b3a0958053b9b398b3a7b895b495b095b754))).map Grid.toRows)
private def box12134_2_gram27_run32 : Option (Grid 12) := box12134_2_gram27_run32Rows.map Grid.ofRows
private theorem box12134_2_gram27_run32_eq : (box12134_2_gram27_run0.bind (run row12134Orientation.signs 14 0xb3a7b395b75475a3b493b3a0958053b9b398b3a7b895b495b095b754)) = box12134_2_gram27_run32 := by decide +kernel

private theorem box12134_2_gram27_run : box12134_2_gram23_right.bind (run row12134Orientation.signs 46 0xb3a7b395b75475a3b493b3a0958053b9b398b3a7b895b495b095b754b0549031403143ba54b95098b3a79580b0a4917475a390a3a093a0739031403197ba5398b495b76575b491749783708397ba95ba54ba54b9b4a991a487a3a893) = box12134_2_gram27_run32 :=
  run_from_eq row12134Orientation.signs 32 14 0xb3a7b395b75475a3b493b3a0958053b9b398b3a7b895b495b095b754b0549031403143ba54b95098b3a79580b0a4917475a390a3a093a0739031403197ba5398b495b76575b491749783708397ba95ba54ba54b9b4a991a487a3a893 box12134_2_gram27_run0_eq (box12134_2_gram27_run32_eq)

def box12134_2_gram27 : Tree 12 := .close 46 0xb3a7b395b75475a3b493b3a0958053b9b398b3a7b895b495b095b754b0549031403143ba54b95098b3a79580b0a4917475a390a3a093a0739031403197ba5398b495b76575b491749783708397ba95ba54ba54b9b4a991a487a3a893
private theorem box12134_2_gram27_checked : box12134_2_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram27_run (by decide +kernel)

def box12134_2_gram23 : Tree 12 := .split 0 0x0 9 10 (157610525625455) box12134_2_gram24 box12134_2_gram27
private theorem box12134_2_gram23_checked : box12134_2_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram23_run box12134_2_gram23_left_eq box12134_2_gram23_right_eq box12134_2_gram24_checked box12134_2_gram27_checked

def box12134_2_gram19 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box12134_2_gram20 box12134_2_gram23
private theorem box12134_2_gram19_checked : box12134_2_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram19_run box12134_2_gram19_left_eq box12134_2_gram19_right_eq box12134_2_gram20_checked box12134_2_gram23_checked

private theorem box12134_2_gram28_run : box12134_2_gram18_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram18_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram18_right

private def box12134_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram18_right 0 0 3 10 (-157610525625456) false).map Grid.toRows)
private def box12134_2_gram28_left : Option (Grid 12) := box12134_2_gram28_leftRows.map Grid.ofRows
private theorem box12134_2_gram28_left_eq : splitChild? row12134Orientation.signs box12134_2_gram18_right 0 0 3 10 (-157610525625456) false = box12134_2_gram28_left := by decide +kernel

private def box12134_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram18_right 0 0 3 10 (-157610525625456) true).map Grid.toRows)
private def box12134_2_gram28_right : Option (Grid 12) := box12134_2_gram28_rightRows.map Grid.ofRows
private theorem box12134_2_gram28_right_eq : splitChild? row12134Orientation.signs box12134_2_gram18_right 0 0 3 10 (-157610525625456) true = box12134_2_gram28_right := by decide +kernel

private def box12134_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram28_left.bind (run row12134Orientation.signs 11 0x704340314310407370848493403143a787a3a893a873))).map Grid.toRows)
private def box12134_2_gram29_run0 : Option (Grid 12) := box12134_2_gram29_run0Rows.map Grid.ofRows
private theorem box12134_2_gram29_run0_eq : (box12134_2_gram28_left.bind (run row12134Orientation.signs 11 0x704340314310407370848493403143a787a3a893a873)) = box12134_2_gram29_run0 := by decide +kernel

private theorem box12134_2_gram29_run : box12134_2_gram28_left.bind (run row12134Orientation.signs 11 0x704340314310407370848493403143a787a3a893a873) = box12134_2_gram29_run0 :=
  box12134_2_gram29_run0_eq

def box12134_2_gram29 : Tree 12 := .close 11 0x704340314310407370848493403143a787a3a893a873
private theorem box12134_2_gram29_checked : box12134_2_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram29_run (by decide +kernel)

private def box12134_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram28_right.bind (run row12134Orientation.signs 2 0xb3a7a073))).map Grid.toRows)
private def box12134_2_gram30_run0 : Option (Grid 12) := box12134_2_gram30_run0Rows.map Grid.ofRows
private theorem box12134_2_gram30_run0_eq : (box12134_2_gram28_right.bind (run row12134Orientation.signs 2 0xb3a7a073)) = box12134_2_gram30_run0 := by decide +kernel

private theorem box12134_2_gram30_run : box12134_2_gram28_right.bind (run row12134Orientation.signs 2 0xb3a7a073) = box12134_2_gram30_run0 :=
  box12134_2_gram30_run0_eq

private def box12134_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram30_run0 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram30_left : Option (Grid 12) := box12134_2_gram30_leftRows.map Grid.ofRows
private theorem box12134_2_gram30_left_eq : splitChild? row12134Orientation.signs box12134_2_gram30_run0 0 0 9 10 (157610525625455) false = box12134_2_gram30_left := by decide +kernel

private def box12134_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram30_run0 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram30_right : Option (Grid 12) := box12134_2_gram30_rightRows.map Grid.ofRows
private theorem box12134_2_gram30_right_eq : splitChild? row12134Orientation.signs box12134_2_gram30_run0 0 0 9 10 (157610525625455) true = box12134_2_gram30_right := by decide +kernel

private def box12134_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram30_left.bind (run row12134Orientation.signs 3 0x43ba97bab4a9))).map Grid.toRows)
private def box12134_2_gram31_run0 : Option (Grid 12) := box12134_2_gram31_run0Rows.map Grid.ofRows
private theorem box12134_2_gram31_run0_eq : (box12134_2_gram30_left.bind (run row12134Orientation.signs 3 0x43ba97bab4a9)) = box12134_2_gram31_run0 := by decide +kernel

private theorem box12134_2_gram31_run : box12134_2_gram30_left.bind (run row12134Orientation.signs 3 0x43ba97bab4a9) = box12134_2_gram31_run0 :=
  box12134_2_gram31_run0_eq

private def box12134_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram31_run0 0 0 3 9 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram31_left : Option (Grid 12) := box12134_2_gram31_leftRows.map Grid.ofRows
private theorem box12134_2_gram31_left_eq : splitChild? row12134Orientation.signs box12134_2_gram31_run0 0 0 3 9 (86682027774670) false = box12134_2_gram31_left := by decide +kernel

private def box12134_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram31_run0 0 0 3 9 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram31_right : Option (Grid 12) := box12134_2_gram31_rightRows.map Grid.ofRows
private theorem box12134_2_gram31_right_eq : splitChild? row12134Orientation.signs box12134_2_gram31_run0 0 0 3 9 (86682027774670) true = box12134_2_gram31_right := by decide +kernel

private def box12134_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram31_left.bind (run row12134Orientation.signs 4 0xb39443bab3948193))).map Grid.toRows)
private def box12134_2_gram32_run0 : Option (Grid 12) := box12134_2_gram32_run0Rows.map Grid.ofRows
private theorem box12134_2_gram32_run0_eq : (box12134_2_gram31_left.bind (run row12134Orientation.signs 4 0xb39443bab3948193)) = box12134_2_gram32_run0 := by decide +kernel

private theorem box12134_2_gram32_run : box12134_2_gram31_left.bind (run row12134Orientation.signs 4 0xb39443bab3948193) = box12134_2_gram32_run0 :=
  box12134_2_gram32_run0_eq

private def box12134_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram32_run0 0 0 3 10 (-133967693008528) false).map Grid.toRows)
private def box12134_2_gram32_left : Option (Grid 12) := box12134_2_gram32_leftRows.map Grid.ofRows
private theorem box12134_2_gram32_left_eq : splitChild? row12134Orientation.signs box12134_2_gram32_run0 0 0 3 10 (-133967693008528) false = box12134_2_gram32_left := by decide +kernel

private def box12134_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram32_run0 0 0 3 10 (-133967693008528) true).map Grid.toRows)
private def box12134_2_gram32_right : Option (Grid 12) := box12134_2_gram32_rightRows.map Grid.ofRows
private theorem box12134_2_gram32_right_eq : splitChild? row12134Orientation.signs box12134_2_gram32_run0 0 0 3 10 (-133967693008528) true = box12134_2_gram32_right := by decide +kernel

private def box12134_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram32_left.bind (run row12134Orientation.signs 23 0x4087879470848074847197414031431091a74087a1947194708481748493978391838173403143ba87a3a893a873))).map Grid.toRows)
private def box12134_2_gram33_run0 : Option (Grid 12) := box12134_2_gram33_run0Rows.map Grid.ofRows
private theorem box12134_2_gram33_run0_eq : (box12134_2_gram32_left.bind (run row12134Orientation.signs 23 0x4087879470848074847197414031431091a74087a1947194708481748493978391838173403143ba87a3a893a873)) = box12134_2_gram33_run0 := by decide +kernel

private theorem box12134_2_gram33_run : box12134_2_gram32_left.bind (run row12134Orientation.signs 23 0x4087879470848074847197414031431091a74087a1947194708481748493978391838173403143ba87a3a893a873) = box12134_2_gram33_run0 :=
  box12134_2_gram33_run0_eq

def box12134_2_gram33 : Tree 12 := .close 23 0x4087879470848074847197414031431091a74087a1947194708481748493978391838173403143ba87a3a893a873
private theorem box12134_2_gram33_checked : box12134_2_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram33_run (by decide +kernel)

private def box12134_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram32_right.bind (run row12134Orientation.signs 14 0x419791a47194a9749174974191a7a19497a397839183817387a3a893))).map Grid.toRows)
private def box12134_2_gram34_run0 : Option (Grid 12) := box12134_2_gram34_run0Rows.map Grid.ofRows
private theorem box12134_2_gram34_run0_eq : (box12134_2_gram32_right.bind (run row12134Orientation.signs 14 0x419791a47194a9749174974191a7a19497a397839183817387a3a893)) = box12134_2_gram34_run0 := by decide +kernel

private theorem box12134_2_gram34_run : box12134_2_gram32_right.bind (run row12134Orientation.signs 14 0x419791a47194a9749174974191a7a19497a397839183817387a3a893) = box12134_2_gram34_run0 :=
  box12134_2_gram34_run0_eq

def box12134_2_gram34 : Tree 12 := .close 14 0x419791a47194a9749174974191a7a19497a397839183817387a3a893
private theorem box12134_2_gram34_checked : box12134_2_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram34_run (by decide +kernel)

def box12134_2_gram32 : Tree 12 := .split 4 0xb39443bab3948193 3 10 (-133967693008528) box12134_2_gram33 box12134_2_gram34
private theorem box12134_2_gram32_checked : box12134_2_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram32_run box12134_2_gram32_left_eq box12134_2_gram32_right_eq box12134_2_gram33_checked box12134_2_gram34_checked

private def box12134_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram31_right.bind (run row12134Orientation.signs 32 0x8741873174b981a78497a19471949174974191a7a194719497839183a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193))).map Grid.toRows)
private def box12134_2_gram35_run0 : Option (Grid 12) := box12134_2_gram35_run0Rows.map Grid.ofRows
private theorem box12134_2_gram35_run0_eq : (box12134_2_gram31_right.bind (run row12134Orientation.signs 32 0x8741873174b981a78497a19471949174974191a7a194719497839183a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193)) = box12134_2_gram35_run0 := by decide +kernel

private def box12134_2_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram35_run0.bind (run row12134Orientation.signs 2 0x87418731))).map Grid.toRows)
private def box12134_2_gram35_run32 : Option (Grid 12) := box12134_2_gram35_run32Rows.map Grid.ofRows
private theorem box12134_2_gram35_run32_eq : (box12134_2_gram35_run0.bind (run row12134Orientation.signs 2 0x87418731)) = box12134_2_gram35_run32 := by decide +kernel

private theorem box12134_2_gram35_run : box12134_2_gram31_right.bind (run row12134Orientation.signs 34 0x8741873174b981a78497a19471949174974191a7a194719497839183a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193) = box12134_2_gram35_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0x8741873174b981a78497a19471949174974191a7a194719497839183a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193 box12134_2_gram35_run0_eq (box12134_2_gram35_run32_eq)

def box12134_2_gram35 : Tree 12 := .close 34 0x8741873174b981a78497a19471949174974191a7a194719497839183a8738173874187a3a8738173874187a38493a873874143bab3948493817343bab39487a3a8938193
private theorem box12134_2_gram35_checked : box12134_2_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram35_run (by decide +kernel)

def box12134_2_gram31 : Tree 12 := .split 3 0x43ba97bab4a9 3 9 (86682027774670) box12134_2_gram32 box12134_2_gram35
private theorem box12134_2_gram31_checked : box12134_2_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram31_run box12134_2_gram31_left_eq box12134_2_gram31_right_eq box12134_2_gram32_checked box12134_2_gram35_checked

private def box12134_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram30_right.bind (run row12134Orientation.signs 28 0xa871874181a0a890a19487a390a38193a09391838173a073903170a8a895917487a3a0939783903197ba95ba84baa8b9b4a991a487a3a893))).map Grid.toRows)
private def box12134_2_gram36_run0 : Option (Grid 12) := box12134_2_gram36_run0Rows.map Grid.ofRows
private theorem box12134_2_gram36_run0_eq : (box12134_2_gram30_right.bind (run row12134Orientation.signs 28 0xa871874181a0a890a19487a390a38193a09391838173a073903170a8a895917487a3a0939783903197ba95ba84baa8b9b4a991a487a3a893)) = box12134_2_gram36_run0 := by decide +kernel

private theorem box12134_2_gram36_run : box12134_2_gram30_right.bind (run row12134Orientation.signs 28 0xa871874181a0a890a19487a390a38193a09391838173a073903170a8a895917487a3a0939783903197ba95ba84baa8b9b4a991a487a3a893) = box12134_2_gram36_run0 :=
  box12134_2_gram36_run0_eq

def box12134_2_gram36 : Tree 12 := .close 28 0xa871874181a0a890a19487a390a38193a09391838173a073903170a8a895917487a3a0939783903197ba95ba84baa8b9b4a991a487a3a893
private theorem box12134_2_gram36_checked : box12134_2_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram36_run (by decide +kernel)

def box12134_2_gram30 : Tree 12 := .split 2 0xb3a7a073 9 10 (157610525625455) box12134_2_gram31 box12134_2_gram36
private theorem box12134_2_gram30_checked : box12134_2_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram30_run box12134_2_gram30_left_eq box12134_2_gram30_right_eq box12134_2_gram31_checked box12134_2_gram36_checked

def box12134_2_gram28 : Tree 12 := .split 0 0x0 3 10 (-157610525625456) box12134_2_gram29 box12134_2_gram30
private theorem box12134_2_gram28_checked : box12134_2_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram28_run box12134_2_gram28_left_eq box12134_2_gram28_right_eq box12134_2_gram29_checked box12134_2_gram30_checked

def box12134_2_gram18 : Tree 12 := .split 1 0x91a4 3 9 (63039195157742) box12134_2_gram19 box12134_2_gram28
private theorem box12134_2_gram18_checked : box12134_2_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram18_run box12134_2_gram18_left_eq box12134_2_gram18_right_eq box12134_2_gram19_checked box12134_2_gram28_checked

def box12134_2_gram2 : Tree 12 := .split 1 0xa173 9 10 (110324860391599) box12134_2_gram3 box12134_2_gram18
theorem box12134_2_gram2_checked : box12134_2_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram2_run box12134_2_gram2_left_eq box12134_2_gram2_right_eq box12134_2_gram3_checked box12134_2_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
