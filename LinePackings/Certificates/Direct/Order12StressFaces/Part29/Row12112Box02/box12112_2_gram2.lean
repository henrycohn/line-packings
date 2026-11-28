module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032))).map Grid.toRows)
private def box12112_2_gram2_run0 : Option (Grid 12) := box12112_2_gram2_run0Rows.map Grid.ofRows
private theorem box12112_2_gram2_run0_eq : (box12112_2_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032)) = box12112_2_gram2_run0 := by decide +kernel

private theorem box12112_2_gram2_run : box12112_2_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032) = box12112_2_gram2_run0 :=
  box12112_2_gram2_run0_eq

private def box12112_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram2_run0 0 0 2 8 (-109511385614276) false).map Grid.toRows)
private def box12112_2_gram2_left : Option (Grid 12) := box12112_2_gram2_leftRows.map Grid.ofRows
private theorem box12112_2_gram2_left_eq : splitChild? row12112Orientation.signs box12112_2_gram2_run0 0 0 2 8 (-109511385614276) false = box12112_2_gram2_left := by decide +kernel

private def box12112_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram2_run0 0 0 2 8 (-109511385614276) true).map Grid.toRows)
private def box12112_2_gram2_right : Option (Grid 12) := box12112_2_gram2_rightRows.map Grid.ofRows
private theorem box12112_2_gram2_right_eq : splitChild? row12112Orientation.signs box12112_2_gram2_run0 0 0 2 8 (-109511385614276) true = box12112_2_gram2_right := by decide +kernel

private def box12112_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram3_run0 : Option (Grid 12) := box12112_2_gram3_run0Rows.map Grid.ofRows
private theorem box12112_2_gram3_run0_eq : (box12112_2_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram3_run0 := by decide +kernel

private theorem box12112_2_gram3_run : box12112_2_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram3_run0 :=
  box12112_2_gram3_run0_eq

private def box12112_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram3_run0 0 0 3 6 (-135304879362187) false).map Grid.toRows)
private def box12112_2_gram3_left : Option (Grid 12) := box12112_2_gram3_leftRows.map Grid.ofRows
private theorem box12112_2_gram3_left_eq : splitChild? row12112Orientation.signs box12112_2_gram3_run0 0 0 3 6 (-135304879362187) false = box12112_2_gram3_left := by decide +kernel

private def box12112_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram3_run0 0 0 3 6 (-135304879362187) true).map Grid.toRows)
private def box12112_2_gram3_right : Option (Grid 12) := box12112_2_gram3_rightRows.map Grid.ofRows
private theorem box12112_2_gram3_right_eq : splitChild? row12112Orientation.signs box12112_2_gram3_run0 0 0 3 6 (-135304879362187) true = box12112_2_gram3_right := by decide +kernel

private def box12112_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram3_left.bind (run row12112Orientation.signs 12 0x208772969276768372836398928792868273726386323260))).map Grid.toRows)
private def box12112_2_gram4_run0 : Option (Grid 12) := box12112_2_gram4_run0Rows.map Grid.ofRows
private theorem box12112_2_gram4_run0_eq : (box12112_2_gram3_left.bind (run row12112Orientation.signs 12 0x208772969276768372836398928792868273726386323260)) = box12112_2_gram4_run0 := by decide +kernel

private theorem box12112_2_gram4_run : box12112_2_gram3_left.bind (run row12112Orientation.signs 12 0x208772969276768372836398928792868273726386323260) = box12112_2_gram4_run0 :=
  box12112_2_gram4_run0_eq

def box12112_2_gram4 : Tree 12 := .close 12 0x208772969276768372836398928792868273726386323260
private theorem box12112_2_gram4_checked : box12112_2_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram4_run (by decide +kernel)

private def box12112_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_2_gram5_run0 : Option (Grid 12) := box12112_2_gram5_run0Rows.map Grid.ofRows
private theorem box12112_2_gram5_run0_eq : (box12112_2_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_2_gram5_run0 := by decide +kernel

private theorem box12112_2_gram5_run : box12112_2_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_2_gram5_run0 :=
  box12112_2_gram5_run0_eq

private def box12112_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram5_run0 0 0 2 8 (-156926711306594) false).map Grid.toRows)
private def box12112_2_gram5_left : Option (Grid 12) := box12112_2_gram5_leftRows.map Grid.ofRows
private theorem box12112_2_gram5_left_eq : splitChild? row12112Orientation.signs box12112_2_gram5_run0 0 0 2 8 (-156926711306594) false = box12112_2_gram5_left := by decide +kernel

private def box12112_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram5_run0 0 0 2 8 (-156926711306594) true).map Grid.toRows)
private def box12112_2_gram5_right : Option (Grid 12) := box12112_2_gram5_rightRows.map Grid.ofRows
private theorem box12112_2_gram5_right_eq : splitChild? row12112Orientation.signs box12112_2_gram5_run0 0 0 2 8 (-156926711306594) true = box12112_2_gram5_right := by decide +kernel

private def box12112_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram5_left.bind (run row12112Orientation.signs 20 0x53966593659295829372653292712130321072982197729692769285728321309286328576838632))).map Grid.toRows)
private def box12112_2_gram6_run0 : Option (Grid 12) := box12112_2_gram6_run0Rows.map Grid.ofRows
private theorem box12112_2_gram6_run0_eq : (box12112_2_gram5_left.bind (run row12112Orientation.signs 20 0x53966593659295829372653292712130321072982197729692769285728321309286328576838632)) = box12112_2_gram6_run0 := by decide +kernel

private theorem box12112_2_gram6_run : box12112_2_gram5_left.bind (run row12112Orientation.signs 20 0x53966593659295829372653292712130321072982197729692769285728321309286328576838632) = box12112_2_gram6_run0 :=
  box12112_2_gram6_run0_eq

def box12112_2_gram6 : Tree 12 := .close 20 0x53966593659295829372653292712130321072982197729692769285728321309286328576838632
private theorem box12112_2_gram6_checked : box12112_2_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram6_run (by decide +kernel)

private theorem box12112_2_gram7_run : box12112_2_gram5_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram5_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram5_right

private def box12112_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram5_right 0 0 2 3 (59133312961319) false).map Grid.toRows)
private def box12112_2_gram7_left : Option (Grid 12) := box12112_2_gram7_leftRows.map Grid.ofRows
private theorem box12112_2_gram7_left_eq : splitChild? row12112Orientation.signs box12112_2_gram5_right 0 0 2 3 (59133312961319) false = box12112_2_gram7_left := by decide +kernel

private def box12112_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram5_right 0 0 2 3 (59133312961319) true).map Grid.toRows)
private def box12112_2_gram7_right : Option (Grid 12) := box12112_2_gram7_rightRows.map Grid.ofRows
private theorem box12112_2_gram7_right_eq : splitChild? row12112Orientation.signs box12112_2_gram5_right 0 0 2 3 (59133312961319) true = box12112_2_gram7_right := by decide +kernel

private def box12112_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_2_gram8_run0 : Option (Grid 12) := box12112_2_gram8_run0Rows.map Grid.ofRows
private theorem box12112_2_gram8_run0_eq : (box12112_2_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_2_gram8_run0 := by decide +kernel

private theorem box12112_2_gram8_run : box12112_2_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_2_gram8_run0 :=
  box12112_2_gram8_run0_eq

private def box12112_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram8_run0 0 0 3 6 (-111044385336394) false).map Grid.toRows)
private def box12112_2_gram8_left : Option (Grid 12) := box12112_2_gram8_leftRows.map Grid.ofRows
private theorem box12112_2_gram8_left_eq : splitChild? row12112Orientation.signs box12112_2_gram8_run0 0 0 3 6 (-111044385336394) false = box12112_2_gram8_left := by decide +kernel

private def box12112_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram8_run0 0 0 3 6 (-111044385336394) true).map Grid.toRows)
private def box12112_2_gram8_right : Option (Grid 12) := box12112_2_gram8_rightRows.map Grid.ofRows
private theorem box12112_2_gram8_right_eq : splitChild? row12112Orientation.signs box12112_2_gram8_run0 0 0 3 6 (-111044385336394) true = box12112_2_gram8_right := by decide +kernel

private def box12112_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram8_left.bind (run row12112Orientation.signs 3 0x867393626532))).map Grid.toRows)
private def box12112_2_gram9_run0 : Option (Grid 12) := box12112_2_gram9_run0Rows.map Grid.ofRows
private theorem box12112_2_gram9_run0_eq : (box12112_2_gram8_left.bind (run row12112Orientation.signs 3 0x867393626532)) = box12112_2_gram9_run0 := by decide +kernel

private theorem box12112_2_gram9_run : box12112_2_gram8_left.bind (run row12112Orientation.signs 3 0x867393626532) = box12112_2_gram9_run0 :=
  box12112_2_gram9_run0_eq

private def box12112_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram9_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram9_left : Option (Grid 12) := box12112_2_gram9_leftRows.map Grid.ofRows
private theorem box12112_2_gram9_left_eq : splitChild? row12112Orientation.signs box12112_2_gram9_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram9_left := by decide +kernel

private def box12112_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram9_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram9_right : Option (Grid 12) := box12112_2_gram9_rightRows.map Grid.ofRows
private theorem box12112_2_gram9_right_eq : splitChild? row12112Orientation.signs box12112_2_gram9_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram9_right := by decide +kernel

private def box12112_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram9_left.bind (run row12112Orientation.signs 7 0x9563958293626398928665828632))).map Grid.toRows)
private def box12112_2_gram10_run0 : Option (Grid 12) := box12112_2_gram10_run0Rows.map Grid.ofRows
private theorem box12112_2_gram10_run0_eq : (box12112_2_gram9_left.bind (run row12112Orientation.signs 7 0x9563958293626398928665828632)) = box12112_2_gram10_run0 := by decide +kernel

private theorem box12112_2_gram10_run : box12112_2_gram9_left.bind (run row12112Orientation.signs 7 0x9563958293626398928665828632) = box12112_2_gram10_run0 :=
  box12112_2_gram10_run0_eq

def box12112_2_gram10 : Tree 12 := .close 7 0x9563958293626398928665828632
private theorem box12112_2_gram10_checked : box12112_2_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram10_run (by decide +kernel)

private theorem box12112_2_gram11_run : box12112_2_gram9_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram9_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram9_right

private def box12112_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram9_right 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram11_left : Option (Grid 12) := box12112_2_gram11_leftRows.map Grid.ofRows
private theorem box12112_2_gram11_left_eq : splitChild? row12112Orientation.signs box12112_2_gram9_right 0 0 2 3 (36907023595479) false = box12112_2_gram11_left := by decide +kernel

private def box12112_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram9_right 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram11_right : Option (Grid 12) := box12112_2_gram11_rightRows.map Grid.ofRows
private theorem box12112_2_gram11_right_eq : splitChild? row12112Orientation.signs box12112_2_gram9_right 0 0 2 3 (36907023595479) true = box12112_2_gram11_right := by decide +kernel

private def box12112_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram11_left.bind (run row12112Orientation.signs 3 0x639893628632))).map Grid.toRows)
private def box12112_2_gram12_run0 : Option (Grid 12) := box12112_2_gram12_run0Rows.map Grid.ofRows
private theorem box12112_2_gram12_run0_eq : (box12112_2_gram11_left.bind (run row12112Orientation.signs 3 0x639893628632)) = box12112_2_gram12_run0 := by decide +kernel

private theorem box12112_2_gram12_run : box12112_2_gram11_left.bind (run row12112Orientation.signs 3 0x639893628632) = box12112_2_gram12_run0 :=
  box12112_2_gram12_run0_eq

def box12112_2_gram12 : Tree 12 := .close 3 0x639893628632
private theorem box12112_2_gram12_checked : box12112_2_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram12_run (by decide +kernel)

private def box12112_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram11_right.bind (run row12112Orientation.signs 7 0x9286928595628632653292712130))).map Grid.toRows)
private def box12112_2_gram13_run0 : Option (Grid 12) := box12112_2_gram13_run0Rows.map Grid.ofRows
private theorem box12112_2_gram13_run0_eq : (box12112_2_gram11_right.bind (run row12112Orientation.signs 7 0x9286928595628632653292712130)) = box12112_2_gram13_run0 := by decide +kernel

private theorem box12112_2_gram13_run : box12112_2_gram11_right.bind (run row12112Orientation.signs 7 0x9286928595628632653292712130) = box12112_2_gram13_run0 :=
  box12112_2_gram13_run0_eq

def box12112_2_gram13 : Tree 12 := .close 7 0x9286928595628632653292712130
private theorem box12112_2_gram13_checked : box12112_2_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram13_run (by decide +kernel)

def box12112_2_gram11 : Tree 12 := .split 0 0x0 2 3 (36907023595479) box12112_2_gram12 box12112_2_gram13
private theorem box12112_2_gram11_checked : box12112_2_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram11_run box12112_2_gram11_left_eq box12112_2_gram11_right_eq box12112_2_gram12_checked box12112_2_gram13_checked

def box12112_2_gram9 : Tree 12 := .split 3 0x867393626532 2 8 (-133219048460435) box12112_2_gram10 box12112_2_gram11
private theorem box12112_2_gram9_checked : box12112_2_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram9_run box12112_2_gram9_left_eq box12112_2_gram9_right_eq box12112_2_gram10_checked box12112_2_gram11_checked

private def box12112_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram8_right.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_2_gram14_run0 : Option (Grid 12) := box12112_2_gram14_run0Rows.map Grid.ofRows
private theorem box12112_2_gram14_run0_eq : (box12112_2_gram8_right.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_2_gram14_run0 := by decide +kernel

private theorem box12112_2_gram14_run : box12112_2_gram8_right.bind (run row12112Orientation.signs 2 0x86736532) = box12112_2_gram14_run0 :=
  box12112_2_gram14_run0_eq

private def box12112_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram14_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram14_left : Option (Grid 12) := box12112_2_gram14_leftRows.map Grid.ofRows
private theorem box12112_2_gram14_left_eq : splitChild? row12112Orientation.signs box12112_2_gram14_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram14_left := by decide +kernel

private def box12112_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram14_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram14_right : Option (Grid 12) := box12112_2_gram14_rightRows.map Grid.ofRows
private theorem box12112_2_gram14_right_eq : splitChild? row12112Orientation.signs box12112_2_gram14_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram14_right := by decide +kernel

private def box12112_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram14_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632))).map Grid.toRows)
private def box12112_2_gram15_run0 : Option (Grid 12) := box12112_2_gram15_run0Rows.map Grid.ofRows
private theorem box12112_2_gram15_run0_eq : (box12112_2_gram14_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632)) = box12112_2_gram15_run0 := by decide +kernel

private theorem box12112_2_gram15_run : box12112_2_gram14_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632) = box12112_2_gram15_run0 :=
  box12112_2_gram15_run0_eq

def box12112_2_gram15 : Tree 12 := .close 10 0x6398867363989365958293629271728365828632
private theorem box12112_2_gram15_checked : box12112_2_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram15_run (by decide +kernel)

private theorem box12112_2_gram16_run : box12112_2_gram14_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram14_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram14_right

private def box12112_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram14_right 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram16_left : Option (Grid 12) := box12112_2_gram16_leftRows.map Grid.ofRows
private theorem box12112_2_gram16_left_eq : splitChild? row12112Orientation.signs box12112_2_gram14_right 0 0 2 3 (36907023595479) false = box12112_2_gram16_left := by decide +kernel

private def box12112_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram14_right 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram16_right : Option (Grid 12) := box12112_2_gram16_rightRows.map Grid.ofRows
private theorem box12112_2_gram16_right_eq : splitChild? row12112Orientation.signs box12112_2_gram14_right 0 0 2 3 (36907023595479) true = box12112_2_gram16_right := by decide +kernel

private def box12112_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram16_left.bind (run row12112Orientation.signs 9 0x829692859563538293628632653292712130))).map Grid.toRows)
private def box12112_2_gram17_run0 : Option (Grid 12) := box12112_2_gram17_run0Rows.map Grid.ofRows
private theorem box12112_2_gram17_run0_eq : (box12112_2_gram16_left.bind (run row12112Orientation.signs 9 0x829692859563538293628632653292712130)) = box12112_2_gram17_run0 := by decide +kernel

private theorem box12112_2_gram17_run : box12112_2_gram16_left.bind (run row12112Orientation.signs 9 0x829692859563538293628632653292712130) = box12112_2_gram17_run0 :=
  box12112_2_gram17_run0_eq

def box12112_2_gram17 : Tree 12 := .close 9 0x829692859563538293628632653292712130
private theorem box12112_2_gram17_checked : box12112_2_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram17_run (by decide +kernel)

private def box12112_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram16_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130))).map Grid.toRows)
private def box12112_2_gram18_run0 : Option (Grid 12) := box12112_2_gram18_run0Rows.map Grid.ofRows
private theorem box12112_2_gram18_run0_eq : (box12112_2_gram16_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130)) = box12112_2_gram18_run0 := by decide +kernel

private theorem box12112_2_gram18_run : box12112_2_gram16_right.bind (run row12112Orientation.signs 11 0x92868695928595639582956293628632653292712130) = box12112_2_gram18_run0 :=
  box12112_2_gram18_run0_eq

def box12112_2_gram18 : Tree 12 := .close 11 0x92868695928595639582956293628632653292712130
private theorem box12112_2_gram18_checked : box12112_2_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram18_run (by decide +kernel)

def box12112_2_gram16 : Tree 12 := .split 0 0x0 2 3 (36907023595479) box12112_2_gram17 box12112_2_gram18
private theorem box12112_2_gram16_checked : box12112_2_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram16_run box12112_2_gram16_left_eq box12112_2_gram16_right_eq box12112_2_gram17_checked box12112_2_gram18_checked

def box12112_2_gram14 : Tree 12 := .split 2 0x86736532 2 8 (-133219048460435) box12112_2_gram15 box12112_2_gram16
private theorem box12112_2_gram14_checked : box12112_2_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram14_run box12112_2_gram14_left_eq box12112_2_gram14_right_eq box12112_2_gram15_checked box12112_2_gram16_checked

def box12112_2_gram8 : Tree 12 := .split 3 0x927172832130 3 6 (-111044385336394) box12112_2_gram9 box12112_2_gram14
private theorem box12112_2_gram8_checked : box12112_2_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram8_run box12112_2_gram8_left_eq box12112_2_gram8_right_eq box12112_2_gram9_checked box12112_2_gram14_checked

private def box12112_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_2_gram19_run0 : Option (Grid 12) := box12112_2_gram19_run0Rows.map Grid.ofRows
private theorem box12112_2_gram19_run0_eq : (box12112_2_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_2_gram19_run0 := by decide +kernel

private theorem box12112_2_gram19_run : box12112_2_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_2_gram19_run0 :=
  box12112_2_gram19_run0_eq

def box12112_2_gram19 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_2_gram19_checked : box12112_2_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram19_run (by decide +kernel)

def box12112_2_gram7 : Tree 12 := .split 0 0x0 2 3 (59133312961319) box12112_2_gram8 box12112_2_gram19
private theorem box12112_2_gram7_checked : box12112_2_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram7_run box12112_2_gram7_left_eq box12112_2_gram7_right_eq box12112_2_gram8_checked box12112_2_gram19_checked

def box12112_2_gram5 : Tree 12 := .split 1 0x7263 2 8 (-156926711306594) box12112_2_gram6 box12112_2_gram7
private theorem box12112_2_gram5_checked : box12112_2_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram5_run box12112_2_gram5_left_eq box12112_2_gram5_right_eq box12112_2_gram6_checked box12112_2_gram7_checked

def box12112_2_gram3 : Tree 12 := .split 1 0x7283 3 6 (-135304879362187) box12112_2_gram4 box12112_2_gram5
private theorem box12112_2_gram3_checked : box12112_2_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram3_run box12112_2_gram3_left_eq box12112_2_gram3_right_eq box12112_2_gram4_checked box12112_2_gram5_checked

private theorem box12112_2_gram20_run : box12112_2_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram2_right

private def box12112_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram2_right 0 0 3 6 (-135304879362187) false).map Grid.toRows)
private def box12112_2_gram20_left : Option (Grid 12) := box12112_2_gram20_leftRows.map Grid.ofRows
private theorem box12112_2_gram20_left_eq : splitChild? row12112Orientation.signs box12112_2_gram2_right 0 0 3 6 (-135304879362187) false = box12112_2_gram20_left := by decide +kernel

private def box12112_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram2_right 0 0 3 6 (-135304879362187) true).map Grid.toRows)
private def box12112_2_gram20_right : Option (Grid 12) := box12112_2_gram20_rightRows.map Grid.ofRows
private theorem box12112_2_gram20_right_eq : splitChild? row12112Orientation.signs box12112_2_gram2_right 0 0 3 6 (-135304879362187) true = box12112_2_gram20_right := by decide +kernel

private def box12112_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram20_left.bind (run row12112Orientation.signs 14 0x639886739362326086306398936260323260863092b6b26360323260))).map Grid.toRows)
private def box12112_2_gram21_run0 : Option (Grid 12) := box12112_2_gram21_run0Rows.map Grid.ofRows
private theorem box12112_2_gram21_run0_eq : (box12112_2_gram20_left.bind (run row12112Orientation.signs 14 0x639886739362326086306398936260323260863092b6b26360323260)) = box12112_2_gram21_run0 := by decide +kernel

private theorem box12112_2_gram21_run : box12112_2_gram20_left.bind (run row12112Orientation.signs 14 0x639886739362326086306398936260323260863092b6b26360323260) = box12112_2_gram21_run0 :=
  box12112_2_gram21_run0_eq

def box12112_2_gram21 : Tree 12 := .close 14 0x639886739362326086306398936260323260863092b6b26360323260
private theorem box12112_2_gram21_checked : box12112_2_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram21_run (by decide +kernel)

private def box12112_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram20_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_2_gram22_run0 : Option (Grid 12) := box12112_2_gram22_run0Rows.map Grid.ofRows
private theorem box12112_2_gram22_run0_eq : (box12112_2_gram20_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_2_gram22_run0 := by decide +kernel

private theorem box12112_2_gram22_run : box12112_2_gram20_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_2_gram22_run0 :=
  box12112_2_gram22_run0_eq

private def box12112_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram22_run0 0 0 2 8 (-62096059921958) false).map Grid.toRows)
private def box12112_2_gram22_left : Option (Grid 12) := box12112_2_gram22_leftRows.map Grid.ofRows
private theorem box12112_2_gram22_left_eq : splitChild? row12112Orientation.signs box12112_2_gram22_run0 0 0 2 8 (-62096059921958) false = box12112_2_gram22_left := by decide +kernel

private def box12112_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram22_run0 0 0 2 8 (-62096059921958) true).map Grid.toRows)
private def box12112_2_gram22_right : Option (Grid 12) := box12112_2_gram22_rightRows.map Grid.ofRows
private theorem box12112_2_gram22_right_eq : splitChild? row12112Orientation.signs box12112_2_gram22_run0 0 0 2 8 (-62096059921958) true = box12112_2_gram22_right := by decide +kernel

private theorem box12112_2_gram23_run : box12112_2_gram22_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram22_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram22_left

private def box12112_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram22_left 0 0 2 3 (59133312961319) false).map Grid.toRows)
private def box12112_2_gram23_left : Option (Grid 12) := box12112_2_gram23_leftRows.map Grid.ofRows
private theorem box12112_2_gram23_left_eq : splitChild? row12112Orientation.signs box12112_2_gram22_left 0 0 2 3 (59133312961319) false = box12112_2_gram23_left := by decide +kernel

private def box12112_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram22_left 0 0 2 3 (59133312961319) true).map Grid.toRows)
private def box12112_2_gram23_right : Option (Grid 12) := box12112_2_gram23_rightRows.map Grid.ofRows
private theorem box12112_2_gram23_right_eq : splitChild? row12112Orientation.signs box12112_2_gram22_left 0 0 2 3 (59133312961319) true = box12112_2_gram23_right := by decide +kernel

private theorem box12112_2_gram24_run : box12112_2_gram23_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram23_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram23_left

private def box12112_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram23_left 0 0 3 6 (-111044385336394) false).map Grid.toRows)
private def box12112_2_gram24_left : Option (Grid 12) := box12112_2_gram24_leftRows.map Grid.ofRows
private theorem box12112_2_gram24_left_eq : splitChild? row12112Orientation.signs box12112_2_gram23_left 0 0 3 6 (-111044385336394) false = box12112_2_gram24_left := by decide +kernel

private def box12112_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram23_left 0 0 3 6 (-111044385336394) true).map Grid.toRows)
private def box12112_2_gram24_right : Option (Grid 12) := box12112_2_gram24_rightRows.map Grid.ofRows
private theorem box12112_2_gram24_right_eq : splitChild? row12112Orientation.signs box12112_2_gram23_left 0 0 3 6 (-111044385336394) true = box12112_2_gram24_right := by decide +kernel

private def box12112_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram24_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_2_gram25_run0 : Option (Grid 12) := box12112_2_gram25_run0Rows.map Grid.ofRows
private theorem box12112_2_gram25_run0_eq : (box12112_2_gram24_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_2_gram25_run0 := by decide +kernel

private theorem box12112_2_gram25_run : box12112_2_gram24_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_2_gram25_run0 :=
  box12112_2_gram25_run0_eq

private def box12112_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram25_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram25_left : Option (Grid 12) := box12112_2_gram25_leftRows.map Grid.ofRows
private theorem box12112_2_gram25_left_eq : splitChild? row12112Orientation.signs box12112_2_gram25_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram25_left := by decide +kernel

private def box12112_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram25_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram25_right : Option (Grid 12) := box12112_2_gram25_rightRows.map Grid.ofRows
private theorem box12112_2_gram25_right_eq : splitChild? row12112Orientation.signs box12112_2_gram25_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram25_right := by decide +kernel

private def box12112_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram25_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram26_run0 : Option (Grid 12) := box12112_2_gram26_run0Rows.map Grid.ofRows
private theorem box12112_2_gram26_run0_eq : (box12112_2_gram25_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram26_run0 := by decide +kernel

private theorem box12112_2_gram26_run : box12112_2_gram25_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram26_run0 :=
  box12112_2_gram26_run0_eq

private def box12112_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram26_run0 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram26_left : Option (Grid 12) := box12112_2_gram26_leftRows.map Grid.ofRows
private theorem box12112_2_gram26_left_eq : splitChild? row12112Orientation.signs box12112_2_gram26_run0 0 0 2 3 (36907023595479) false = box12112_2_gram26_left := by decide +kernel

private def box12112_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram26_run0 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram26_right : Option (Grid 12) := box12112_2_gram26_rightRows.map Grid.ofRows
private theorem box12112_2_gram26_right_eq : splitChild? row12112Orientation.signs box12112_2_gram26_run0 0 0 2 3 (36907023595479) true = box12112_2_gram26_right := by decide +kernel

private def box12112_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram26_left.bind (run row12112Orientation.signs 5 0x63989362863292712130))).map Grid.toRows)
private def box12112_2_gram27_run0 : Option (Grid 12) := box12112_2_gram27_run0Rows.map Grid.ofRows
private theorem box12112_2_gram27_run0_eq : (box12112_2_gram26_left.bind (run row12112Orientation.signs 5 0x63989362863292712130)) = box12112_2_gram27_run0 := by decide +kernel

private theorem box12112_2_gram27_run : box12112_2_gram26_left.bind (run row12112Orientation.signs 5 0x63989362863292712130) = box12112_2_gram27_run0 :=
  box12112_2_gram27_run0_eq

def box12112_2_gram27 : Tree 12 := .close 5 0x63989362863292712130
private theorem box12112_2_gram27_checked : box12112_2_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram27_run (by decide +kernel)

private def box12112_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram26_right.bind (run row12112Orientation.signs 8 0x20878296729692867683863292712130))).map Grid.toRows)
private def box12112_2_gram28_run0 : Option (Grid 12) := box12112_2_gram28_run0Rows.map Grid.ofRows
private theorem box12112_2_gram28_run0_eq : (box12112_2_gram26_right.bind (run row12112Orientation.signs 8 0x20878296729692867683863292712130)) = box12112_2_gram28_run0 := by decide +kernel

private theorem box12112_2_gram28_run : box12112_2_gram26_right.bind (run row12112Orientation.signs 8 0x20878296729692867683863292712130) = box12112_2_gram28_run0 :=
  box12112_2_gram28_run0_eq

def box12112_2_gram28 : Tree 12 := .close 8 0x20878296729692867683863292712130
private theorem box12112_2_gram28_checked : box12112_2_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram28_run (by decide +kernel)

def box12112_2_gram26 : Tree 12 := .split 1 0x7283 2 3 (36907023595479) box12112_2_gram27 box12112_2_gram28
private theorem box12112_2_gram26_checked : box12112_2_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram26_run box12112_2_gram26_left_eq box12112_2_gram26_right_eq box12112_2_gram27_checked box12112_2_gram28_checked

private def box12112_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram25_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram29_run0 : Option (Grid 12) := box12112_2_gram29_run0Rows.map Grid.ofRows
private theorem box12112_2_gram29_run0_eq : (box12112_2_gram25_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram29_run0 := by decide +kernel

private theorem box12112_2_gram29_run : box12112_2_gram25_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram29_run0 :=
  box12112_2_gram29_run0_eq

private def box12112_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram29_run0 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram29_left : Option (Grid 12) := box12112_2_gram29_leftRows.map Grid.ofRows
private theorem box12112_2_gram29_left_eq : splitChild? row12112Orientation.signs box12112_2_gram29_run0 0 0 2 3 (36907023595479) false = box12112_2_gram29_left := by decide +kernel

private def box12112_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram29_run0 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram29_right : Option (Grid 12) := box12112_2_gram29_rightRows.map Grid.ofRows
private theorem box12112_2_gram29_right_eq : splitChild? row12112Orientation.signs box12112_2_gram29_run0 0 0 2 3 (36907023595479) true = box12112_2_gram29_right := by decide +kernel

private def box12112_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram29_left.bind (run row12112Orientation.signs 7 0x6398936286329287728386526532))).map Grid.toRows)
private def box12112_2_gram30_run0 : Option (Grid 12) := box12112_2_gram30_run0Rows.map Grid.ofRows
private theorem box12112_2_gram30_run0_eq : (box12112_2_gram29_left.bind (run row12112Orientation.signs 7 0x6398936286329287728386526532)) = box12112_2_gram30_run0 := by decide +kernel

private theorem box12112_2_gram30_run : box12112_2_gram29_left.bind (run row12112Orientation.signs 7 0x6398936286329287728386526532) = box12112_2_gram30_run0 :=
  box12112_2_gram30_run0_eq

def box12112_2_gram30 : Tree 12 := .close 7 0x6398936286329287728386526532
private theorem box12112_2_gram30_checked : box12112_2_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram30_run (by decide +kernel)

private def box12112_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram29_right.bind (run row12112Orientation.signs 6 0x829692839362863292712130))).map Grid.toRows)
private def box12112_2_gram31_run0 : Option (Grid 12) := box12112_2_gram31_run0Rows.map Grid.ofRows
private theorem box12112_2_gram31_run0_eq : (box12112_2_gram29_right.bind (run row12112Orientation.signs 6 0x829692839362863292712130)) = box12112_2_gram31_run0 := by decide +kernel

private theorem box12112_2_gram31_run : box12112_2_gram29_right.bind (run row12112Orientation.signs 6 0x829692839362863292712130) = box12112_2_gram31_run0 :=
  box12112_2_gram31_run0_eq

def box12112_2_gram31 : Tree 12 := .close 6 0x829692839362863292712130
private theorem box12112_2_gram31_checked : box12112_2_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram31_run (by decide +kernel)

def box12112_2_gram29 : Tree 12 := .split 1 0x7283 2 3 (36907023595479) box12112_2_gram30 box12112_2_gram31
private theorem box12112_2_gram29_checked : box12112_2_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram29_run box12112_2_gram29_left_eq box12112_2_gram29_right_eq box12112_2_gram30_checked box12112_2_gram31_checked

def box12112_2_gram25 : Tree 12 := .split 1 0x8673 2 8 (-85803722768117) box12112_2_gram26 box12112_2_gram29
private theorem box12112_2_gram25_checked : box12112_2_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram25_run box12112_2_gram25_left_eq box12112_2_gram25_right_eq box12112_2_gram26_checked box12112_2_gram29_checked

private def box12112_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram24_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_2_gram32_run0 : Option (Grid 12) := box12112_2_gram32_run0Rows.map Grid.ofRows
private theorem box12112_2_gram32_run0_eq : (box12112_2_gram24_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_2_gram32_run0 := by decide +kernel

private theorem box12112_2_gram32_run : box12112_2_gram24_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_2_gram32_run0 :=
  box12112_2_gram32_run0_eq

private def box12112_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram32_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram32_left : Option (Grid 12) := box12112_2_gram32_leftRows.map Grid.ofRows
private theorem box12112_2_gram32_left_eq : splitChild? row12112Orientation.signs box12112_2_gram32_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram32_left := by decide +kernel

private def box12112_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram32_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram32_right : Option (Grid 12) := box12112_2_gram32_rightRows.map Grid.ofRows
private theorem box12112_2_gram32_right_eq : splitChild? row12112Orientation.signs box12112_2_gram32_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram32_right := by decide +kernel

private def box12112_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram32_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram33_run0 : Option (Grid 12) := box12112_2_gram33_run0Rows.map Grid.ofRows
private theorem box12112_2_gram33_run0_eq : (box12112_2_gram32_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram33_run0 := by decide +kernel

private theorem box12112_2_gram33_run : box12112_2_gram32_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram33_run0 :=
  box12112_2_gram33_run0_eq

private def box12112_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram33_run0 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram33_left : Option (Grid 12) := box12112_2_gram33_leftRows.map Grid.ofRows
private theorem box12112_2_gram33_left_eq : splitChild? row12112Orientation.signs box12112_2_gram33_run0 0 0 2 3 (36907023595479) false = box12112_2_gram33_left := by decide +kernel

private def box12112_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram33_run0 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram33_right : Option (Grid 12) := box12112_2_gram33_rightRows.map Grid.ofRows
private theorem box12112_2_gram33_right_eq : splitChild? row12112Orientation.signs box12112_2_gram33_run0 0 0 2 3 (36907023595479) true = box12112_2_gram33_right := by decide +kernel

private def box12112_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram33_left.bind (run row12112Orientation.signs 20 0x82969286928595638652659863989563936286326532639892839362863292877283538286526532))).map Grid.toRows)
private def box12112_2_gram34_run0 : Option (Grid 12) := box12112_2_gram34_run0Rows.map Grid.ofRows
private theorem box12112_2_gram34_run0_eq : (box12112_2_gram33_left.bind (run row12112Orientation.signs 20 0x82969286928595638652659863989563936286326532639892839362863292877283538286526532)) = box12112_2_gram34_run0 := by decide +kernel

private theorem box12112_2_gram34_run : box12112_2_gram33_left.bind (run row12112Orientation.signs 20 0x82969286928595638652659863989563936286326532639892839362863292877283538286526532) = box12112_2_gram34_run0 :=
  box12112_2_gram34_run0_eq

def box12112_2_gram34 : Tree 12 := .close 20 0x82969286928595638652659863989563936286326532639892839362863292877283538286526532
private theorem box12112_2_gram34_checked : box12112_2_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram34_run (by decide +kernel)

private def box12112_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram33_right.bind (run row12112Orientation.signs 10 0x8296928595639562863265329283936292712130))).map Grid.toRows)
private def box12112_2_gram35_run0 : Option (Grid 12) := box12112_2_gram35_run0Rows.map Grid.ofRows
private theorem box12112_2_gram35_run0_eq : (box12112_2_gram33_right.bind (run row12112Orientation.signs 10 0x8296928595639562863265329283936292712130)) = box12112_2_gram35_run0 := by decide +kernel

private theorem box12112_2_gram35_run : box12112_2_gram33_right.bind (run row12112Orientation.signs 10 0x8296928595639562863265329283936292712130) = box12112_2_gram35_run0 :=
  box12112_2_gram35_run0_eq

def box12112_2_gram35 : Tree 12 := .close 10 0x8296928595639562863265329283936292712130
private theorem box12112_2_gram35_checked : box12112_2_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram35_run (by decide +kernel)

def box12112_2_gram33 : Tree 12 := .split 1 0x7283 2 3 (36907023595479) box12112_2_gram34 box12112_2_gram35
private theorem box12112_2_gram33_checked : box12112_2_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram33_run box12112_2_gram33_left_eq box12112_2_gram33_right_eq box12112_2_gram34_checked box12112_2_gram35_checked

private def box12112_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram32_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_2_gram36_run0 : Option (Grid 12) := box12112_2_gram36_run0Rows.map Grid.ofRows
private theorem box12112_2_gram36_run0_eq : (box12112_2_gram32_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_2_gram36_run0 := by decide +kernel

private theorem box12112_2_gram36_run : box12112_2_gram32_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_2_gram36_run0 :=
  box12112_2_gram36_run0_eq

private def box12112_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram36_run0 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram36_left : Option (Grid 12) := box12112_2_gram36_leftRows.map Grid.ofRows
private theorem box12112_2_gram36_left_eq : splitChild? row12112Orientation.signs box12112_2_gram36_run0 0 0 2 3 (36907023595479) false = box12112_2_gram36_left := by decide +kernel

private def box12112_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram36_run0 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram36_right : Option (Grid 12) := box12112_2_gram36_rightRows.map Grid.ofRows
private theorem box12112_2_gram36_right_eq : splitChild? row12112Orientation.signs box12112_2_gram36_run0 0 0 2 3 (36907023595479) true = box12112_2_gram36_right := by decide +kernel

private def box12112_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram36_left.bind (run row12112Orientation.signs 23 0x61949184648291826182845242312180813261324381218081328170429892838073936270329287728386322130))).map Grid.toRows)
private def box12112_2_gram37_run0 : Option (Grid 12) := box12112_2_gram37_run0Rows.map Grid.ofRows
private theorem box12112_2_gram37_run0_eq : (box12112_2_gram36_left.bind (run row12112Orientation.signs 23 0x61949184648291826182845242312180813261324381218081328170429892838073936270329287728386322130)) = box12112_2_gram37_run0 := by decide +kernel

private theorem box12112_2_gram37_run : box12112_2_gram36_left.bind (run row12112Orientation.signs 23 0x61949184648291826182845242312180813261324381218081328170429892838073936270329287728386322130) = box12112_2_gram37_run0 :=
  box12112_2_gram37_run0_eq

def box12112_2_gram37 : Tree 12 := .close 23 0x61949184648291826182845242312180813261324381218081328170429892838073936270329287728386322130
private theorem box12112_2_gram37_checked : box12112_2_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram37_run (by decide +kernel)

private def box12112_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram36_right.bind (run row12112Orientation.signs 21 0x864286328432428184314321648043104210639886324031639893628632438192839362813292712130))).map Grid.toRows)
private def box12112_2_gram38_run0 : Option (Grid 12) := box12112_2_gram38_run0Rows.map Grid.ofRows
private theorem box12112_2_gram38_run0_eq : (box12112_2_gram36_right.bind (run row12112Orientation.signs 21 0x864286328432428184314321648043104210639886324031639893628632438192839362813292712130)) = box12112_2_gram38_run0 := by decide +kernel

private theorem box12112_2_gram38_run : box12112_2_gram36_right.bind (run row12112Orientation.signs 21 0x864286328432428184314321648043104210639886324031639893628632438192839362813292712130) = box12112_2_gram38_run0 :=
  box12112_2_gram38_run0_eq

def box12112_2_gram38 : Tree 12 := .close 21 0x864286328432428184314321648043104210639886324031639893628632438192839362813292712130
private theorem box12112_2_gram38_checked : box12112_2_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram38_run (by decide +kernel)

def box12112_2_gram36 : Tree 12 := .split 2 0x42858652 2 3 (36907023595479) box12112_2_gram37 box12112_2_gram38
private theorem box12112_2_gram36_checked : box12112_2_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram36_run box12112_2_gram36_left_eq box12112_2_gram36_right_eq box12112_2_gram37_checked box12112_2_gram38_checked

def box12112_2_gram32 : Tree 12 := .split 1 0x6532 2 8 (-85803722768117) box12112_2_gram33 box12112_2_gram36
private theorem box12112_2_gram32_checked : box12112_2_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram32_run box12112_2_gram32_left_eq box12112_2_gram32_right_eq box12112_2_gram33_checked box12112_2_gram36_checked

def box12112_2_gram24 : Tree 12 := .split 0 0x0 3 6 (-111044385336394) box12112_2_gram25 box12112_2_gram32
private theorem box12112_2_gram24_checked : box12112_2_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram24_run box12112_2_gram24_left_eq box12112_2_gram24_right_eq box12112_2_gram25_checked box12112_2_gram32_checked

private def box12112_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram23_right.bind (run row12112Orientation.signs 9 0x927121307283326072638632653260326320))).map Grid.toRows)
private def box12112_2_gram39_run0 : Option (Grid 12) := box12112_2_gram39_run0Rows.map Grid.ofRows
private theorem box12112_2_gram39_run0_eq : (box12112_2_gram23_right.bind (run row12112Orientation.signs 9 0x927121307283326072638632653260326320)) = box12112_2_gram39_run0 := by decide +kernel

private theorem box12112_2_gram39_run : box12112_2_gram23_right.bind (run row12112Orientation.signs 9 0x927121307283326072638632653260326320) = box12112_2_gram39_run0 :=
  box12112_2_gram39_run0_eq

private def box12112_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram39_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram39_left : Option (Grid 12) := box12112_2_gram39_leftRows.map Grid.ofRows
private theorem box12112_2_gram39_left_eq : splitChild? row12112Orientation.signs box12112_2_gram39_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram39_left := by decide +kernel

private def box12112_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram39_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram39_right : Option (Grid 12) := box12112_2_gram39_rightRows.map Grid.ofRows
private theorem box12112_2_gram39_right_eq : splitChild? row12112Orientation.signs box12112_2_gram39_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram39_right := by decide +kernel

private def box12112_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram39_left.bind (run row12112Orientation.signs 11 0x92869276928576837283956286329271829672838632))).map Grid.toRows)
private def box12112_2_gram40_run0 : Option (Grid 12) := box12112_2_gram40_run0Rows.map Grid.ofRows
private theorem box12112_2_gram40_run0_eq : (box12112_2_gram39_left.bind (run row12112Orientation.signs 11 0x92869276928576837283956286329271829672838632)) = box12112_2_gram40_run0 := by decide +kernel

private theorem box12112_2_gram40_run : box12112_2_gram39_left.bind (run row12112Orientation.signs 11 0x92869276928576837283956286329271829672838632) = box12112_2_gram40_run0 :=
  box12112_2_gram40_run0_eq

def box12112_2_gram40 : Tree 12 := .close 11 0x92869276928576837283956286329271829672838632
private theorem box12112_2_gram40_checked : box12112_2_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram40_run (by decide +kernel)

private theorem box12112_2_gram41_run : box12112_2_gram39_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram39_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram39_right

private def box12112_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram39_right 0 0 2 3 (78956396789238) false).map Grid.toRows)
private def box12112_2_gram41_left : Option (Grid 12) := box12112_2_gram41_leftRows.map Grid.ofRows
private theorem box12112_2_gram41_left_eq : splitChild? row12112Orientation.signs box12112_2_gram39_right 0 0 2 3 (78956396789238) false = box12112_2_gram41_left := by decide +kernel

private def box12112_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram39_right 0 0 2 3 (78956396789238) true).map Grid.toRows)
private def box12112_2_gram41_right : Option (Grid 12) := box12112_2_gram41_rightRows.map Grid.ofRows
private theorem box12112_2_gram41_right_eq : splitChild? row12112Orientation.signs box12112_2_gram39_right 0 0 2 3 (78956396789238) true = box12112_2_gram41_right := by decide +kernel

private def box12112_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram41_left.bind (run row12112Orientation.signs 14 0x92869276768372838692863282969286927172837183918281322130))).map Grid.toRows)
private def box12112_2_gram42_run0 : Option (Grid 12) := box12112_2_gram42_run0Rows.map Grid.ofRows
private theorem box12112_2_gram42_run0_eq : (box12112_2_gram41_left.bind (run row12112Orientation.signs 14 0x92869276768372838692863282969286927172837183918281322130)) = box12112_2_gram42_run0 := by decide +kernel

private theorem box12112_2_gram42_run : box12112_2_gram41_left.bind (run row12112Orientation.signs 14 0x92869276768372838692863282969286927172837183918281322130) = box12112_2_gram42_run0 :=
  box12112_2_gram42_run0_eq

def box12112_2_gram42 : Tree 12 := .close 14 0x92869276768372838692863282969286927172837183918281322130
private theorem box12112_2_gram42_checked : box12112_2_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram42_run (by decide +kernel)

private def box12112_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram41_right.bind (run row12112Orientation.signs 11 0x92869276928576837283956395629362863265326320))).map Grid.toRows)
private def box12112_2_gram43_run0 : Option (Grid 12) := box12112_2_gram43_run0Rows.map Grid.ofRows
private theorem box12112_2_gram43_run0_eq : (box12112_2_gram41_right.bind (run row12112Orientation.signs 11 0x92869276928576837283956395629362863265326320)) = box12112_2_gram43_run0 := by decide +kernel

private theorem box12112_2_gram43_run : box12112_2_gram41_right.bind (run row12112Orientation.signs 11 0x92869276928576837283956395629362863265326320) = box12112_2_gram43_run0 :=
  box12112_2_gram43_run0_eq

def box12112_2_gram43 : Tree 12 := .close 11 0x92869276928576837283956395629362863265326320
private theorem box12112_2_gram43_checked : box12112_2_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram43_run (by decide +kernel)

def box12112_2_gram41 : Tree 12 := .split 0 0x0 2 3 (78956396789238) box12112_2_gram42 box12112_2_gram43
private theorem box12112_2_gram41_checked : box12112_2_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram41_run box12112_2_gram41_left_eq box12112_2_gram41_right_eq box12112_2_gram42_checked box12112_2_gram43_checked

def box12112_2_gram39 : Tree 12 := .split 9 0x927121307283326072638632653260326320 2 8 (-85803722768117) box12112_2_gram40 box12112_2_gram41
private theorem box12112_2_gram39_checked : box12112_2_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram39_run box12112_2_gram39_left_eq box12112_2_gram39_right_eq box12112_2_gram40_checked box12112_2_gram41_checked

def box12112_2_gram23 : Tree 12 := .split 0 0x0 2 3 (59133312961319) box12112_2_gram24 box12112_2_gram39
private theorem box12112_2_gram23_checked : box12112_2_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram23_run box12112_2_gram23_left_eq box12112_2_gram23_right_eq box12112_2_gram24_checked box12112_2_gram39_checked

private def box12112_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram22_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_2_gram44_run0 : Option (Grid 12) := box12112_2_gram44_run0Rows.map Grid.ofRows
private theorem box12112_2_gram44_run0_eq : (box12112_2_gram22_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_2_gram44_run0 := by decide +kernel

private theorem box12112_2_gram44_run : box12112_2_gram22_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_2_gram44_run0 :=
  box12112_2_gram44_run0_eq

private def box12112_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram44_run0 0 0 2 3 (59133312961319) false).map Grid.toRows)
private def box12112_2_gram44_left : Option (Grid 12) := box12112_2_gram44_leftRows.map Grid.ofRows
private theorem box12112_2_gram44_left_eq : splitChild? row12112Orientation.signs box12112_2_gram44_run0 0 0 2 3 (59133312961319) false = box12112_2_gram44_left := by decide +kernel

private def box12112_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram44_run0 0 0 2 3 (59133312961319) true).map Grid.toRows)
private def box12112_2_gram44_right : Option (Grid 12) := box12112_2_gram44_rightRows.map Grid.ofRows
private theorem box12112_2_gram44_right_eq : splitChild? row12112Orientation.signs box12112_2_gram44_run0 0 0 2 3 (59133312961319) true = box12112_2_gram44_right := by decide +kernel

private def box12112_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram44_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_2_gram45_run0 : Option (Grid 12) := box12112_2_gram45_run0Rows.map Grid.ofRows
private theorem box12112_2_gram45_run0_eq : (box12112_2_gram44_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_2_gram45_run0 := by decide +kernel

private theorem box12112_2_gram45_run : box12112_2_gram44_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_2_gram45_run0 :=
  box12112_2_gram45_run0_eq

private def box12112_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram45_run0 0 0 3 6 (-111044385336394) false).map Grid.toRows)
private def box12112_2_gram45_left : Option (Grid 12) := box12112_2_gram45_leftRows.map Grid.ofRows
private theorem box12112_2_gram45_left_eq : splitChild? row12112Orientation.signs box12112_2_gram45_run0 0 0 3 6 (-111044385336394) false = box12112_2_gram45_left := by decide +kernel

private def box12112_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram45_run0 0 0 3 6 (-111044385336394) true).map Grid.toRows)
private def box12112_2_gram45_right : Option (Grid 12) := box12112_2_gram45_rightRows.map Grid.ofRows
private theorem box12112_2_gram45_right_eq : splitChild? row12112Orientation.signs box12112_2_gram45_run0 0 0 3 6 (-111044385336394) true = box12112_2_gram45_right := by decide +kernel

private theorem box12112_2_gram46_run : box12112_2_gram45_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram45_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram45_left

private def box12112_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram45_left 0 0 2 8 (-38388397075799) false).map Grid.toRows)
private def box12112_2_gram46_left : Option (Grid 12) := box12112_2_gram46_leftRows.map Grid.ofRows
private theorem box12112_2_gram46_left_eq : splitChild? row12112Orientation.signs box12112_2_gram45_left 0 0 2 8 (-38388397075799) false = box12112_2_gram46_left := by decide +kernel

private def box12112_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram45_left 0 0 2 8 (-38388397075799) true).map Grid.toRows)
private def box12112_2_gram46_right : Option (Grid 12) := box12112_2_gram46_rightRows.map Grid.ofRows
private theorem box12112_2_gram46_right_eq : splitChild? row12112Orientation.signs box12112_2_gram45_left 0 0 2 8 (-38388397075799) true = box12112_2_gram46_right := by decide +kernel

private theorem box12112_2_gram47_run : box12112_2_gram46_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram46_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram46_left

private def box12112_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram46_left 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram47_left : Option (Grid 12) := box12112_2_gram47_leftRows.map Grid.ofRows
private theorem box12112_2_gram47_left_eq : splitChild? row12112Orientation.signs box12112_2_gram46_left 0 0 2 3 (36907023595479) false = box12112_2_gram47_left := by decide +kernel

private def box12112_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram46_left 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram47_right : Option (Grid 12) := box12112_2_gram47_rightRows.map Grid.ofRows
private theorem box12112_2_gram47_right_eq : splitChild? row12112Orientation.signs box12112_2_gram46_left 0 0 2 3 (36907023595479) true = box12112_2_gram47_right := by decide +kernel

private def box12112_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram47_left.bind (run row12112Orientation.signs 10 0x8431842143212130429892839362927121808132))).map Grid.toRows)
private def box12112_2_gram48_run0 : Option (Grid 12) := box12112_2_gram48_run0Rows.map Grid.ofRows
private theorem box12112_2_gram48_run0_eq : (box12112_2_gram47_left.bind (run row12112Orientation.signs 10 0x8431842143212130429892839362927121808132)) = box12112_2_gram48_run0 := by decide +kernel

private theorem box12112_2_gram48_run : box12112_2_gram47_left.bind (run row12112Orientation.signs 10 0x8431842143212130429892839362927121808132) = box12112_2_gram48_run0 :=
  box12112_2_gram48_run0_eq

def box12112_2_gram48 : Tree 12 := .close 10 0x8431842143212130429892839362927121808132
private theorem box12112_2_gram48_checked : box12112_2_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram48_run (by decide +kernel)

private def box12112_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram47_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130))).map Grid.toRows)
private def box12112_2_gram49_run0 : Option (Grid 12) := box12112_2_gram49_run0Rows.map Grid.ofRows
private theorem box12112_2_gram49_run0_eq : (box12112_2_gram47_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130)) = box12112_2_gram49_run0 := by decide +kernel

private theorem box12112_2_gram49_run : box12112_2_gram47_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130) = box12112_2_gram49_run0 :=
  box12112_2_gram49_run0_eq

def box12112_2_gram49 : Tree 12 := .close 8 0x81949182842142109286863281322130
private theorem box12112_2_gram49_checked : box12112_2_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram49_run (by decide +kernel)

def box12112_2_gram47 : Tree 12 := .split 0 0x0 2 3 (36907023595479) box12112_2_gram48 box12112_2_gram49
private theorem box12112_2_gram47_checked : box12112_2_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram46_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram47_run box12112_2_gram47_left_eq box12112_2_gram47_right_eq box12112_2_gram48_checked box12112_2_gram49_checked

private def box12112_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram46_right.bind (run row12112Orientation.signs 12 0x843184214321218042989283428593757583758253828132))).map Grid.toRows)
private def box12112_2_gram50_run0 : Option (Grid 12) := box12112_2_gram50_run0Rows.map Grid.ofRows
private theorem box12112_2_gram50_run0_eq : (box12112_2_gram46_right.bind (run row12112Orientation.signs 12 0x843184214321218042989283428593757583758253828132)) = box12112_2_gram50_run0 := by decide +kernel

private theorem box12112_2_gram50_run : box12112_2_gram46_right.bind (run row12112Orientation.signs 12 0x843184214321218042989283428593757583758253828132) = box12112_2_gram50_run0 :=
  box12112_2_gram50_run0_eq

def box12112_2_gram50 : Tree 12 := .close 12 0x843184214321218042989283428593757583758253828132
private theorem box12112_2_gram50_checked : box12112_2_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram50_run (by decide +kernel)

def box12112_2_gram46 : Tree 12 := .split 0 0x0 2 8 (-38388397075799) box12112_2_gram47 box12112_2_gram50
private theorem box12112_2_gram46_checked : box12112_2_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram46_run box12112_2_gram46_left_eq box12112_2_gram46_right_eq box12112_2_gram47_checked box12112_2_gram50_checked

private def box12112_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram45_right.bind (run row12112Orientation.signs 3 0x928686526532))).map Grid.toRows)
private def box12112_2_gram51_run0 : Option (Grid 12) := box12112_2_gram51_run0Rows.map Grid.ofRows
private theorem box12112_2_gram51_run0_eq : (box12112_2_gram45_right.bind (run row12112Orientation.signs 3 0x928686526532)) = box12112_2_gram51_run0 := by decide +kernel

private theorem box12112_2_gram51_run : box12112_2_gram45_right.bind (run row12112Orientation.signs 3 0x928686526532) = box12112_2_gram51_run0 :=
  box12112_2_gram51_run0_eq

private def box12112_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram51_run0 0 0 2 8 (-38388397075799) false).map Grid.toRows)
private def box12112_2_gram51_left : Option (Grid 12) := box12112_2_gram51_leftRows.map Grid.ofRows
private theorem box12112_2_gram51_left_eq : splitChild? row12112Orientation.signs box12112_2_gram51_run0 0 0 2 8 (-38388397075799) false = box12112_2_gram51_left := by decide +kernel

private def box12112_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram51_run0 0 0 2 8 (-38388397075799) true).map Grid.toRows)
private def box12112_2_gram51_right : Option (Grid 12) := box12112_2_gram51_rightRows.map Grid.ofRows
private theorem box12112_2_gram51_right_eq : splitChild? row12112Orientation.signs box12112_2_gram51_run0 0 0 2 8 (-38388397075799) true = box12112_2_gram51_right := by decide +kernel

private theorem box12112_2_gram52_run : box12112_2_gram51_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram51_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram51_left

private def box12112_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram51_left 0 0 2 3 (36907023595479) false).map Grid.toRows)
private def box12112_2_gram52_left : Option (Grid 12) := box12112_2_gram52_leftRows.map Grid.ofRows
private theorem box12112_2_gram52_left_eq : splitChild? row12112Orientation.signs box12112_2_gram51_left 0 0 2 3 (36907023595479) false = box12112_2_gram52_left := by decide +kernel

private def box12112_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram51_left 0 0 2 3 (36907023595479) true).map Grid.toRows)
private def box12112_2_gram52_right : Option (Grid 12) := box12112_2_gram52_rightRows.map Grid.ofRows
private theorem box12112_2_gram52_right_eq : splitChild? row12112Orientation.signs box12112_2_gram51_left 0 0 2 3 (36907023595479) true = box12112_2_gram52_right := by decide +kernel

private def box12112_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram52_left.bind (run row12112Orientation.signs 13 0x6194918491828132846164806180218060828632813261328032))).map Grid.toRows)
private def box12112_2_gram53_run0 : Option (Grid 12) := box12112_2_gram53_run0Rows.map Grid.ofRows
private theorem box12112_2_gram53_run0_eq : (box12112_2_gram52_left.bind (run row12112Orientation.signs 13 0x6194918491828132846164806180218060828632813261328032)) = box12112_2_gram53_run0 := by decide +kernel

private theorem box12112_2_gram53_run : box12112_2_gram52_left.bind (run row12112Orientation.signs 13 0x6194918491828132846164806180218060828632813261328032) = box12112_2_gram53_run0 :=
  box12112_2_gram53_run0_eq

def box12112_2_gram53 : Tree 12 := .close 13 0x6194918491828132846164806180218060828632813261328032
private theorem box12112_2_gram53_checked : box12112_2_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram53_run (by decide +kernel)

private def box12112_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram52_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130))).map Grid.toRows)
private def box12112_2_gram54_run0 : Option (Grid 12) := box12112_2_gram54_run0Rows.map Grid.ofRows
private theorem box12112_2_gram54_run0_eq : (box12112_2_gram52_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130)) = box12112_2_gram54_run0 := by decide +kernel

private theorem box12112_2_gram54_run : box12112_2_gram52_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130) = box12112_2_gram54_run0 :=
  box12112_2_gram54_run0_eq

def box12112_2_gram54 : Tree 12 := .close 9 0x819484214298928391829362813292712130
private theorem box12112_2_gram54_checked : box12112_2_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram54_run (by decide +kernel)

def box12112_2_gram52 : Tree 12 := .split 0 0x0 2 3 (36907023595479) box12112_2_gram53 box12112_2_gram54
private theorem box12112_2_gram52_checked : box12112_2_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram52_run box12112_2_gram52_left_eq box12112_2_gram52_right_eq box12112_2_gram53_checked box12112_2_gram54_checked

private def box12112_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram51_right.bind (run row12112Orientation.signs 12 0x619491839182618281326480218061309286608286328132))).map Grid.toRows)
private def box12112_2_gram55_run0 : Option (Grid 12) := box12112_2_gram55_run0Rows.map Grid.ofRows
private theorem box12112_2_gram55_run0_eq : (box12112_2_gram51_right.bind (run row12112Orientation.signs 12 0x619491839182618281326480218061309286608286328132)) = box12112_2_gram55_run0 := by decide +kernel

private theorem box12112_2_gram55_run : box12112_2_gram51_right.bind (run row12112Orientation.signs 12 0x619491839182618281326480218061309286608286328132) = box12112_2_gram55_run0 :=
  box12112_2_gram55_run0_eq

def box12112_2_gram55 : Tree 12 := .close 12 0x619491839182618281326480218061309286608286328132
private theorem box12112_2_gram55_checked : box12112_2_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram55_run (by decide +kernel)

def box12112_2_gram51 : Tree 12 := .split 3 0x928686526532 2 8 (-38388397075799) box12112_2_gram52 box12112_2_gram55
private theorem box12112_2_gram51_checked : box12112_2_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram51_run box12112_2_gram51_left_eq box12112_2_gram51_right_eq box12112_2_gram52_checked box12112_2_gram55_checked

def box12112_2_gram45 : Tree 12 := .split 2 0x72832130 3 6 (-111044385336394) box12112_2_gram46 box12112_2_gram51
private theorem box12112_2_gram45_checked : box12112_2_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram45_run box12112_2_gram45_left_eq box12112_2_gram45_right_eq box12112_2_gram46_checked box12112_2_gram51_checked

private def box12112_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram44_right.bind (run row12112Orientation.signs 12 0x204142314031432132604285603243818421421081322130))).map Grid.toRows)
private def box12112_2_gram56_run0 : Option (Grid 12) := box12112_2_gram56_run0Rows.map Grid.ofRows
private theorem box12112_2_gram56_run0_eq : (box12112_2_gram44_right.bind (run row12112Orientation.signs 12 0x204142314031432132604285603243818421421081322130)) = box12112_2_gram56_run0 := by decide +kernel

private theorem box12112_2_gram56_run : box12112_2_gram44_right.bind (run row12112Orientation.signs 12 0x204142314031432132604285603243818421421081322130) = box12112_2_gram56_run0 :=
  box12112_2_gram56_run0_eq

def box12112_2_gram56 : Tree 12 := .close 12 0x204142314031432132604285603243818421421081322130
private theorem box12112_2_gram56_checked : box12112_2_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram56_run (by decide +kernel)

def box12112_2_gram44 : Tree 12 := .split 1 0x4285 2 3 (59133312961319) box12112_2_gram45 box12112_2_gram56
private theorem box12112_2_gram44_checked : box12112_2_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram44_run box12112_2_gram44_left_eq box12112_2_gram44_right_eq box12112_2_gram45_checked box12112_2_gram56_checked

def box12112_2_gram22 : Tree 12 := .split 1 0x7263 2 8 (-62096059921958) box12112_2_gram23 box12112_2_gram44
private theorem box12112_2_gram22_checked : box12112_2_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram22_run box12112_2_gram22_left_eq box12112_2_gram22_right_eq box12112_2_gram23_checked box12112_2_gram44_checked

def box12112_2_gram20 : Tree 12 := .split 0 0x0 3 6 (-135304879362187) box12112_2_gram21 box12112_2_gram22
private theorem box12112_2_gram20_checked : box12112_2_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram20_run box12112_2_gram20_left_eq box12112_2_gram20_right_eq box12112_2_gram21_checked box12112_2_gram22_checked

def box12112_2_gram2 : Tree 12 := .split 4 0x3260603232606032 2 8 (-109511385614276) box12112_2_gram3 box12112_2_gram20
theorem box12112_2_gram2_checked : box12112_2_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram2_run box12112_2_gram2_left_eq box12112_2_gram2_right_eq box12112_2_gram3_checked box12112_2_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
