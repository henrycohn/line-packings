module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260))).map Grid.toRows)
private def box12112_15_gram2_run0 : Option (Grid 12) := box12112_15_gram2_run0Rows.map Grid.ofRows
private theorem box12112_15_gram2_run0_eq : (box12112_15_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260)) = box12112_15_gram2_run0 := by decide +kernel

private theorem box12112_15_gram2_run : box12112_15_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260) = box12112_15_gram2_run0 :=
  box12112_15_gram2_run0_eq

private def box12112_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram2_run0 0 0 2 8 (-114215972943548) false).map Grid.toRows)
private def box12112_15_gram2_left : Option (Grid 12) := box12112_15_gram2_leftRows.map Grid.ofRows
private theorem box12112_15_gram2_left_eq : splitChild? row12112Orientation.signs box12112_15_gram2_run0 0 0 2 8 (-114215972943548) false = box12112_15_gram2_left := by decide +kernel

private def box12112_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram2_run0 0 0 2 8 (-114215972943548) true).map Grid.toRows)
private def box12112_15_gram2_right : Option (Grid 12) := box12112_15_gram2_rightRows.map Grid.ofRows
private theorem box12112_15_gram2_right_eq : splitChild? row12112Orientation.signs box12112_15_gram2_run0 0 0 2 8 (-114215972943548) true = box12112_15_gram2_right := by decide +kernel

private def box12112_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram3_run0 : Option (Grid 12) := box12112_15_gram3_run0Rows.map Grid.ofRows
private theorem box12112_15_gram3_run0_eq : (box12112_15_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram3_run0 := by decide +kernel

private theorem box12112_15_gram3_run : box12112_15_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram3_run0 :=
  box12112_15_gram3_run0_eq

private def box12112_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram3_run0 0 0 3 6 (-127903257277222) false).map Grid.toRows)
private def box12112_15_gram3_left : Option (Grid 12) := box12112_15_gram3_leftRows.map Grid.ofRows
private theorem box12112_15_gram3_left_eq : splitChild? row12112Orientation.signs box12112_15_gram3_run0 0 0 3 6 (-127903257277222) false = box12112_15_gram3_left := by decide +kernel

private def box12112_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram3_run0 0 0 3 6 (-127903257277222) true).map Grid.toRows)
private def box12112_15_gram3_right : Option (Grid 12) := box12112_15_gram3_rightRows.map Grid.ofRows
private theorem box12112_15_gram3_right_eq : splitChild? row12112Orientation.signs box12112_15_gram3_run0 0 0 3 6 (-127903257277222) true = box12112_15_gram3_right := by decide +kernel

private def box12112_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram3_left.bind (run row12112Orientation.signs 11 0x97627298928792867683728386738273726386323260))).map Grid.toRows)
private def box12112_15_gram4_run0 : Option (Grid 12) := box12112_15_gram4_run0Rows.map Grid.ofRows
private theorem box12112_15_gram4_run0_eq : (box12112_15_gram3_left.bind (run row12112Orientation.signs 11 0x97627298928792867683728386738273726386323260)) = box12112_15_gram4_run0 := by decide +kernel

private theorem box12112_15_gram4_run : box12112_15_gram3_left.bind (run row12112Orientation.signs 11 0x97627298928792867683728386738273726386323260) = box12112_15_gram4_run0 :=
  box12112_15_gram4_run0_eq

def box12112_15_gram4 : Tree 12 := .close 11 0x97627298928792867683728386738273726386323260
private theorem box12112_15_gram4_checked : box12112_15_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram4_run (by decide +kernel)

private def box12112_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_15_gram5_run0 : Option (Grid 12) := box12112_15_gram5_run0Rows.map Grid.ofRows
private theorem box12112_15_gram5_run0_eq : (box12112_15_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_15_gram5_run0 := by decide +kernel

private theorem box12112_15_gram5_run : box12112_15_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_15_gram5_run0 :=
  box12112_15_gram5_run0_eq

private def box12112_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram5_run0 0 0 2 8 (-158853401770349) false).map Grid.toRows)
private def box12112_15_gram5_left : Option (Grid 12) := box12112_15_gram5_leftRows.map Grid.ofRows
private theorem box12112_15_gram5_left_eq : splitChild? row12112Orientation.signs box12112_15_gram5_run0 0 0 2 8 (-158853401770349) false = box12112_15_gram5_left := by decide +kernel

private def box12112_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram5_run0 0 0 2 8 (-158853401770349) true).map Grid.toRows)
private def box12112_15_gram5_right : Option (Grid 12) := box12112_15_gram5_rightRows.map Grid.ofRows
private theorem box12112_15_gram5_right_eq : splitChild? row12112Orientation.signs box12112_15_gram5_run0 0 0 2 8 (-158853401770349) true = box12112_15_gram5_right := by decide +kernel

private def box12112_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632))).map Grid.toRows)
private def box12112_15_gram6_run0 : Option (Grid 12) := box12112_15_gram6_run0Rows.map Grid.ofRows
private theorem box12112_15_gram6_run0_eq : (box12112_15_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632)) = box12112_15_gram6_run0 := by decide +kernel

private theorem box12112_15_gram6_run : box12112_15_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632) = box12112_15_gram6_run0 :=
  box12112_15_gram6_run0_eq

def box12112_15_gram6 : Tree 12 := .close 16 0x9763937263729762763292712130321072982197729692769285768372838632
private theorem box12112_15_gram6_checked : box12112_15_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram6_run (by decide +kernel)

private theorem box12112_15_gram7_run : box12112_15_gram5_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram5_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram5_right

private def box12112_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram5_right 0 0 2 3 (64974010068044) false).map Grid.toRows)
private def box12112_15_gram7_left : Option (Grid 12) := box12112_15_gram7_leftRows.map Grid.ofRows
private theorem box12112_15_gram7_left_eq : splitChild? row12112Orientation.signs box12112_15_gram5_right 0 0 2 3 (64974010068044) false = box12112_15_gram7_left := by decide +kernel

private def box12112_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram5_right 0 0 2 3 (64974010068044) true).map Grid.toRows)
private def box12112_15_gram7_right : Option (Grid 12) := box12112_15_gram7_rightRows.map Grid.ofRows
private theorem box12112_15_gram7_right_eq : splitChild? row12112Orientation.signs box12112_15_gram5_right 0 0 2 3 (64974010068044) true = box12112_15_gram7_right := by decide +kernel

private def box12112_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram7_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram8_run0 : Option (Grid 12) := box12112_15_gram8_run0Rows.map Grid.ofRows
private theorem box12112_15_gram8_run0_eq : (box12112_15_gram7_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram8_run0 := by decide +kernel

private theorem box12112_15_gram8_run : box12112_15_gram7_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram8_run0 :=
  box12112_15_gram8_run0_eq

private def box12112_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram8_run0 0 0 3 6 (-103999926729280) false).map Grid.toRows)
private def box12112_15_gram8_left : Option (Grid 12) := box12112_15_gram8_leftRows.map Grid.ofRows
private theorem box12112_15_gram8_left_eq : splitChild? row12112Orientation.signs box12112_15_gram8_run0 0 0 3 6 (-103999926729280) false = box12112_15_gram8_left := by decide +kernel

private def box12112_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram8_run0 0 0 3 6 (-103999926729280) true).map Grid.toRows)
private def box12112_15_gram8_right : Option (Grid 12) := box12112_15_gram8_rightRows.map Grid.ofRows
private theorem box12112_15_gram8_right_eq : splitChild? row12112Orientation.signs box12112_15_gram8_run0 0 0 3 6 (-103999926729280) true = box12112_15_gram8_right := by decide +kernel

private def box12112_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_15_gram9_run0 : Option (Grid 12) := box12112_15_gram9_run0Rows.map Grid.ofRows
private theorem box12112_15_gram9_run0_eq : (box12112_15_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_15_gram9_run0 := by decide +kernel

private theorem box12112_15_gram9_run : box12112_15_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_15_gram9_run0 :=
  box12112_15_gram9_run0_eq

private def box12112_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram9_run0 0 0 2 8 (-136534687356949) false).map Grid.toRows)
private def box12112_15_gram9_left : Option (Grid 12) := box12112_15_gram9_leftRows.map Grid.ofRows
private theorem box12112_15_gram9_left_eq : splitChild? row12112Orientation.signs box12112_15_gram9_run0 0 0 2 8 (-136534687356949) false = box12112_15_gram9_left := by decide +kernel

private def box12112_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram9_run0 0 0 2 8 (-136534687356949) true).map Grid.toRows)
private def box12112_15_gram9_right : Option (Grid 12) := box12112_15_gram9_rightRows.map Grid.ofRows
private theorem box12112_15_gram9_right_eq : splitChild? row12112Orientation.signs box12112_15_gram9_run0 0 0 2 8 (-136534687356949) true = box12112_15_gram9_right := by decide +kernel

private def box12112_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram9_left.bind (run row12112Orientation.signs 5 0x72989276768372838632))).map Grid.toRows)
private def box12112_15_gram10_run0 : Option (Grid 12) := box12112_15_gram10_run0Rows.map Grid.ofRows
private theorem box12112_15_gram10_run0_eq : (box12112_15_gram9_left.bind (run row12112Orientation.signs 5 0x72989276768372838632)) = box12112_15_gram10_run0 := by decide +kernel

private theorem box12112_15_gram10_run : box12112_15_gram9_left.bind (run row12112Orientation.signs 5 0x72989276768372838632) = box12112_15_gram10_run0 :=
  box12112_15_gram10_run0_eq

def box12112_15_gram10 : Tree 12 := .close 5 0x72989276768372838632
private theorem box12112_15_gram10_checked : box12112_15_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram10_run (by decide +kernel)

private def box12112_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram9_right.bind (run row12112Orientation.signs 3 0x639893729286))).map Grid.toRows)
private def box12112_15_gram11_run0 : Option (Grid 12) := box12112_15_gram11_run0Rows.map Grid.ofRows
private theorem box12112_15_gram11_run0_eq : (box12112_15_gram9_right.bind (run row12112Orientation.signs 3 0x639893729286)) = box12112_15_gram11_run0 := by decide +kernel

private theorem box12112_15_gram11_run : box12112_15_gram9_right.bind (run row12112Orientation.signs 3 0x639893729286) = box12112_15_gram11_run0 :=
  box12112_15_gram11_run0_eq

def box12112_15_gram11 : Tree 12 := .close 3 0x639893729286
private theorem box12112_15_gram11_checked : box12112_15_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram11_run (by decide +kernel)

def box12112_15_gram9 : Tree 12 := .split 3 0x867372638632 2 8 (-136534687356949) box12112_15_gram10 box12112_15_gram11
private theorem box12112_15_gram9_checked : box12112_15_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram9_run box12112_15_gram9_left_eq box12112_15_gram9_right_eq box12112_15_gram10_checked box12112_15_gram11_checked

private def box12112_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram8_right.bind (run row12112Orientation.signs 3 0x867372636532))).map Grid.toRows)
private def box12112_15_gram12_run0 : Option (Grid 12) := box12112_15_gram12_run0Rows.map Grid.ofRows
private theorem box12112_15_gram12_run0_eq : (box12112_15_gram8_right.bind (run row12112Orientation.signs 3 0x867372636532)) = box12112_15_gram12_run0 := by decide +kernel

private theorem box12112_15_gram12_run : box12112_15_gram8_right.bind (run row12112Orientation.signs 3 0x867372636532) = box12112_15_gram12_run0 :=
  box12112_15_gram12_run0_eq

private def box12112_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram12_run0 0 0 2 8 (-136534687356949) false).map Grid.toRows)
private def box12112_15_gram12_left : Option (Grid 12) := box12112_15_gram12_leftRows.map Grid.ofRows
private theorem box12112_15_gram12_left_eq : splitChild? row12112Orientation.signs box12112_15_gram12_run0 0 0 2 8 (-136534687356949) false = box12112_15_gram12_left := by decide +kernel

private def box12112_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram12_run0 0 0 2 8 (-136534687356949) true).map Grid.toRows)
private def box12112_15_gram12_right : Option (Grid 12) := box12112_15_gram12_rightRows.map Grid.ofRows
private theorem box12112_15_gram12_right_eq : splitChild? row12112Orientation.signs box12112_15_gram12_run0 0 0 2 8 (-136534687356949) true = box12112_15_gram12_right := by decide +kernel

private def box12112_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram12_left.bind (run row12112Orientation.signs 14 0x63959563958292716398729892769365958292867683728365828632))).map Grid.toRows)
private def box12112_15_gram13_run0 : Option (Grid 12) := box12112_15_gram13_run0Rows.map Grid.ofRows
private theorem box12112_15_gram13_run0_eq : (box12112_15_gram12_left.bind (run row12112Orientation.signs 14 0x63959563958292716398729892769365958292867683728365828632)) = box12112_15_gram13_run0 := by decide +kernel

private theorem box12112_15_gram13_run : box12112_15_gram12_left.bind (run row12112Orientation.signs 14 0x63959563958292716398729892769365958292867683728365828632) = box12112_15_gram13_run0 :=
  box12112_15_gram13_run0_eq

def box12112_15_gram13 : Tree 12 := .close 14 0x63959563958292716398729892769365958292867683728365828632
private theorem box12112_15_gram13_checked : box12112_15_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram13_run (by decide +kernel)

private theorem box12112_15_gram14_run : box12112_15_gram12_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram12_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram12_right

private def box12112_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram12_right 0 0 2 3 (43331292780582) false).map Grid.toRows)
private def box12112_15_gram14_left : Option (Grid 12) := box12112_15_gram14_leftRows.map Grid.ofRows
private theorem box12112_15_gram14_left_eq : splitChild? row12112Orientation.signs box12112_15_gram12_right 0 0 2 3 (43331292780582) false = box12112_15_gram14_left := by decide +kernel

private def box12112_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram12_right 0 0 2 3 (43331292780582) true).map Grid.toRows)
private def box12112_15_gram14_right : Option (Grid 12) := box12112_15_gram14_rightRows.map Grid.ofRows
private theorem box12112_15_gram14_right_eq : splitChild? row12112Orientation.signs box12112_15_gram12_right 0 0 2 3 (43331292780582) true = box12112_15_gram14_right := by decide +kernel

private def box12112_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram14_left.bind (run row12112Orientation.signs 4 0x9582927172832130))).map Grid.toRows)
private def box12112_15_gram15_run0 : Option (Grid 12) := box12112_15_gram15_run0Rows.map Grid.ofRows
private theorem box12112_15_gram15_run0_eq : (box12112_15_gram14_left.bind (run row12112Orientation.signs 4 0x9582927172832130)) = box12112_15_gram15_run0 := by decide +kernel

private theorem box12112_15_gram15_run : box12112_15_gram14_left.bind (run row12112Orientation.signs 4 0x9582927172832130) = box12112_15_gram15_run0 :=
  box12112_15_gram15_run0_eq

private def box12112_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram15_run0 0 0 3 6 (-92048261455309) false).map Grid.toRows)
private def box12112_15_gram15_left : Option (Grid 12) := box12112_15_gram15_leftRows.map Grid.ofRows
private theorem box12112_15_gram15_left_eq : splitChild? row12112Orientation.signs box12112_15_gram15_run0 0 0 3 6 (-92048261455309) false = box12112_15_gram15_left := by decide +kernel

private def box12112_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram15_run0 0 0 3 6 (-92048261455309) true).map Grid.toRows)
private def box12112_15_gram15_right : Option (Grid 12) := box12112_15_gram15_rightRows.map Grid.ofRows
private theorem box12112_15_gram15_right_eq : splitChild? row12112Orientation.signs box12112_15_gram15_run0 0 0 3 6 (-92048261455309) true = box12112_15_gram15_right := by decide +kernel

private def box12112_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram15_left.bind (run row12112Orientation.signs 5 0x63989365936286326532))).map Grid.toRows)
private def box12112_15_gram16_run0 : Option (Grid 12) := box12112_15_gram16_run0Rows.map Grid.ofRows
private theorem box12112_15_gram16_run0_eq : (box12112_15_gram15_left.bind (run row12112Orientation.signs 5 0x63989365936286326532)) = box12112_15_gram16_run0 := by decide +kernel

private theorem box12112_15_gram16_run : box12112_15_gram15_left.bind (run row12112Orientation.signs 5 0x63989365936286326532) = box12112_15_gram16_run0 :=
  box12112_15_gram16_run0_eq

def box12112_15_gram16 : Tree 12 := .close 5 0x63989365936286326532
private theorem box12112_15_gram16_checked : box12112_15_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram16_run (by decide +kernel)

private def box12112_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram15_right.bind (run row12112Orientation.signs 10 0x9286869592859563958265326398936292868632))).map Grid.toRows)
private def box12112_15_gram17_run0 : Option (Grid 12) := box12112_15_gram17_run0Rows.map Grid.ofRows
private theorem box12112_15_gram17_run0_eq : (box12112_15_gram15_right.bind (run row12112Orientation.signs 10 0x9286869592859563958265326398936292868632)) = box12112_15_gram17_run0 := by decide +kernel

private theorem box12112_15_gram17_run : box12112_15_gram15_right.bind (run row12112Orientation.signs 10 0x9286869592859563958265326398936292868632) = box12112_15_gram17_run0 :=
  box12112_15_gram17_run0_eq

def box12112_15_gram17 : Tree 12 := .close 10 0x9286869592859563958265326398936292868632
private theorem box12112_15_gram17_checked : box12112_15_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram17_run (by decide +kernel)

def box12112_15_gram15 : Tree 12 := .split 4 0x9582927172832130 3 6 (-92048261455309) box12112_15_gram16 box12112_15_gram17
private theorem box12112_15_gram15_checked : box12112_15_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram15_run box12112_15_gram15_left_eq box12112_15_gram15_right_eq box12112_15_gram16_checked box12112_15_gram17_checked

private def box12112_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram14_right.bind (run row12112Orientation.signs 9 0x976276329271729692867683863292712130))).map Grid.toRows)
private def box12112_15_gram18_run0 : Option (Grid 12) := box12112_15_gram18_run0Rows.map Grid.ofRows
private theorem box12112_15_gram18_run0_eq : (box12112_15_gram14_right.bind (run row12112Orientation.signs 9 0x976276329271729692867683863292712130)) = box12112_15_gram18_run0 := by decide +kernel

private theorem box12112_15_gram18_run : box12112_15_gram14_right.bind (run row12112Orientation.signs 9 0x976276329271729692867683863292712130) = box12112_15_gram18_run0 :=
  box12112_15_gram18_run0_eq

def box12112_15_gram18 : Tree 12 := .close 9 0x976276329271729692867683863292712130
private theorem box12112_15_gram18_checked : box12112_15_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram18_run (by decide +kernel)

def box12112_15_gram14 : Tree 12 := .split 0 0x0 2 3 (43331292780582) box12112_15_gram15 box12112_15_gram18
private theorem box12112_15_gram14_checked : box12112_15_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram14_run box12112_15_gram14_left_eq box12112_15_gram14_right_eq box12112_15_gram15_checked box12112_15_gram18_checked

def box12112_15_gram12 : Tree 12 := .split 3 0x867372636532 2 8 (-136534687356949) box12112_15_gram13 box12112_15_gram14
private theorem box12112_15_gram12_checked : box12112_15_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram12_run box12112_15_gram12_left_eq box12112_15_gram12_right_eq box12112_15_gram13_checked box12112_15_gram14_checked

def box12112_15_gram8 : Tree 12 := .split 1 0x7283 3 6 (-103999926729280) box12112_15_gram9 box12112_15_gram12
private theorem box12112_15_gram8_checked : box12112_15_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram8_run box12112_15_gram8_left_eq box12112_15_gram8_right_eq box12112_15_gram9_checked box12112_15_gram12_checked

private def box12112_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram7_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320))).map Grid.toRows)
private def box12112_15_gram19_run0 : Option (Grid 12) := box12112_15_gram19_run0Rows.map Grid.ofRows
private theorem box12112_15_gram19_run0_eq : (box12112_15_gram7_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320)) = box12112_15_gram19_run0 := by decide +kernel

private theorem box12112_15_gram19_run : box12112_15_gram7_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320) = box12112_15_gram19_run0 :=
  box12112_15_gram19_run0_eq

def box12112_15_gram19 : Tree 12 := .close 11 0x92769285768372837263956286326532927121306320
private theorem box12112_15_gram19_checked : box12112_15_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram19_run (by decide +kernel)

def box12112_15_gram7 : Tree 12 := .split 0 0x0 2 3 (64974010068044) box12112_15_gram8 box12112_15_gram19
private theorem box12112_15_gram7_checked : box12112_15_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram7_run box12112_15_gram7_left_eq box12112_15_gram7_right_eq box12112_15_gram8_checked box12112_15_gram19_checked

def box12112_15_gram5 : Tree 12 := .split 1 0x7263 2 8 (-158853401770349) box12112_15_gram6 box12112_15_gram7
private theorem box12112_15_gram5_checked : box12112_15_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram5_run box12112_15_gram5_left_eq box12112_15_gram5_right_eq box12112_15_gram6_checked box12112_15_gram7_checked

def box12112_15_gram3 : Tree 12 := .split 1 0x7283 3 6 (-127903257277222) box12112_15_gram4 box12112_15_gram5
private theorem box12112_15_gram3_checked : box12112_15_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram3_run box12112_15_gram3_left_eq box12112_15_gram3_right_eq box12112_15_gram4_checked box12112_15_gram5_checked

private theorem box12112_15_gram20_run : box12112_15_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram2_right

private def box12112_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram2_right 0 0 3 6 (-127903257277222) false).map Grid.toRows)
private def box12112_15_gram20_left : Option (Grid 12) := box12112_15_gram20_leftRows.map Grid.ofRows
private theorem box12112_15_gram20_left_eq : splitChild? row12112Orientation.signs box12112_15_gram2_right 0 0 3 6 (-127903257277222) false = box12112_15_gram20_left := by decide +kernel

private def box12112_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram2_right 0 0 3 6 (-127903257277222) true).map Grid.toRows)
private def box12112_15_gram20_right : Option (Grid 12) := box12112_15_gram20_rightRows.map Grid.ofRows
private theorem box12112_15_gram20_right_eq : splitChild? row12112Orientation.signs box12112_15_gram2_right 0 0 3 6 (-127903257277222) true = box12112_15_gram20_right := by decide +kernel

private def box12112_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram20_left.bind (run row12112Orientation.signs 9 0x63988630936232606032326092b68673b263))).map Grid.toRows)
private def box12112_15_gram21_run0 : Option (Grid 12) := box12112_15_gram21_run0Rows.map Grid.ofRows
private theorem box12112_15_gram21_run0_eq : (box12112_15_gram20_left.bind (run row12112Orientation.signs 9 0x63988630936232606032326092b68673b263)) = box12112_15_gram21_run0 := by decide +kernel

private theorem box12112_15_gram21_run : box12112_15_gram20_left.bind (run row12112Orientation.signs 9 0x63988630936232606032326092b68673b263) = box12112_15_gram21_run0 :=
  box12112_15_gram21_run0_eq

private def box12112_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram21_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram21_left : Option (Grid 12) := box12112_15_gram21_leftRows.map Grid.ofRows
private theorem box12112_15_gram21_left_eq : splitChild? row12112Orientation.signs box12112_15_gram21_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram21_left := by decide +kernel

private def box12112_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram21_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram21_right : Option (Grid 12) := box12112_15_gram21_rightRows.map Grid.ofRows
private theorem box12112_15_gram21_right_eq : splitChild? row12112Orientation.signs box12112_15_gram21_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram21_right := by decide +kernel

private def box12112_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639886738632))).map Grid.toRows)
private def box12112_15_gram22_run0 : Option (Grid 12) := box12112_15_gram22_run0Rows.map Grid.ofRows
private theorem box12112_15_gram22_run0_eq : (box12112_15_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639886738632)) = box12112_15_gram22_run0 := by decide +kernel

private theorem box12112_15_gram22_run : box12112_15_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639886738632) = box12112_15_gram22_run0 :=
  box12112_15_gram22_run0_eq

def box12112_15_gram22 : Tree 12 := .close 7 0x6398936292868673639886738632
private theorem box12112_15_gram22_checked : box12112_15_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram22_run (by decide +kernel)

private theorem box12112_15_gram23_run : box12112_15_gram21_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram21_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram21_right

private def box12112_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram21_right 0 0 2 3 (47538432962491) false).map Grid.toRows)
private def box12112_15_gram23_left : Option (Grid 12) := box12112_15_gram23_leftRows.map Grid.ofRows
private theorem box12112_15_gram23_left_eq : splitChild? row12112Orientation.signs box12112_15_gram21_right 0 0 2 3 (47538432962491) false = box12112_15_gram23_left := by decide +kernel

private def box12112_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram21_right 0 0 2 3 (47538432962491) true).map Grid.toRows)
private def box12112_15_gram23_right : Option (Grid 12) := box12112_15_gram23_rightRows.map Grid.ofRows
private theorem box12112_15_gram23_right_eq : splitChild? row12112Orientation.signs box12112_15_gram21_right 0 0 2 3 (47538432962491) true = box12112_15_gram23_right := by decide +kernel

private def box12112_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram23_left.bind (run row12112Orientation.signs 13 0x9286869392838673938293628630639882969283867393626032))).map Grid.toRows)
private def box12112_15_gram24_run0 : Option (Grid 12) := box12112_15_gram24_run0Rows.map Grid.ofRows
private theorem box12112_15_gram24_run0_eq : (box12112_15_gram23_left.bind (run row12112Orientation.signs 13 0x9286869392838673938293628630639882969283867393626032)) = box12112_15_gram24_run0 := by decide +kernel

private theorem box12112_15_gram24_run : box12112_15_gram23_left.bind (run row12112Orientation.signs 13 0x9286869392838673938293628630639882969283867393626032) = box12112_15_gram24_run0 :=
  box12112_15_gram24_run0_eq

def box12112_15_gram24 : Tree 12 := .close 13 0x9286869392838673938293628630639882969283867393626032
private theorem box12112_15_gram24_checked : box12112_15_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram24_run (by decide +kernel)

private def box12112_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram23_right.bind (run row12112Orientation.signs 3 0x62b5b2636532))).map Grid.toRows)
private def box12112_15_gram25_run0 : Option (Grid 12) := box12112_15_gram25_run0Rows.map Grid.ofRows
private theorem box12112_15_gram25_run0_eq : (box12112_15_gram23_right.bind (run row12112Orientation.signs 3 0x62b5b2636532)) = box12112_15_gram25_run0 := by decide +kernel

private theorem box12112_15_gram25_run : box12112_15_gram23_right.bind (run row12112Orientation.signs 3 0x62b5b2636532) = box12112_15_gram25_run0 :=
  box12112_15_gram25_run0_eq

def box12112_15_gram25 : Tree 12 := .close 3 0x62b5b2636532
private theorem box12112_15_gram25_checked : box12112_15_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram25_run (by decide +kernel)

def box12112_15_gram23 : Tree 12 := .split 0 0x0 2 3 (47538432962491) box12112_15_gram24 box12112_15_gram25
private theorem box12112_15_gram23_checked : box12112_15_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram23_run box12112_15_gram23_left_eq box12112_15_gram23_right_eq box12112_15_gram24_checked box12112_15_gram25_checked

def box12112_15_gram21 : Tree 12 := .split 9 0x63988630936232606032326092b68673b263 2 8 (-67952274218334) box12112_15_gram22 box12112_15_gram23
private theorem box12112_15_gram21_checked : box12112_15_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram21_run box12112_15_gram21_left_eq box12112_15_gram21_right_eq box12112_15_gram22_checked box12112_15_gram23_checked

private def box12112_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram20_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_15_gram26_run0 : Option (Grid 12) := box12112_15_gram26_run0Rows.map Grid.ofRows
private theorem box12112_15_gram26_run0_eq : (box12112_15_gram20_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_15_gram26_run0 := by decide +kernel

private theorem box12112_15_gram26_run : box12112_15_gram20_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_15_gram26_run0 :=
  box12112_15_gram26_run0_eq

private def box12112_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram26_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram26_left : Option (Grid 12) := box12112_15_gram26_leftRows.map Grid.ofRows
private theorem box12112_15_gram26_left_eq : splitChild? row12112Orientation.signs box12112_15_gram26_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram26_left := by decide +kernel

private def box12112_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram26_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram26_right : Option (Grid 12) := box12112_15_gram26_rightRows.map Grid.ofRows
private theorem box12112_15_gram26_right_eq : splitChild? row12112Orientation.signs box12112_15_gram26_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram26_right := by decide +kernel

private theorem box12112_15_gram27_run : box12112_15_gram26_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram26_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram26_left

private def box12112_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram26_left 0 0 2 3 (64974010068044) false).map Grid.toRows)
private def box12112_15_gram27_left : Option (Grid 12) := box12112_15_gram27_leftRows.map Grid.ofRows
private theorem box12112_15_gram27_left_eq : splitChild? row12112Orientation.signs box12112_15_gram26_left 0 0 2 3 (64974010068044) false = box12112_15_gram27_left := by decide +kernel

private def box12112_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram26_left 0 0 2 3 (64974010068044) true).map Grid.toRows)
private def box12112_15_gram27_right : Option (Grid 12) := box12112_15_gram27_rightRows.map Grid.ofRows
private theorem box12112_15_gram27_right_eq : splitChild? row12112Orientation.signs box12112_15_gram26_left 0 0 2 3 (64974010068044) true = box12112_15_gram27_right := by decide +kernel

private def box12112_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram27_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_15_gram28_run0 : Option (Grid 12) := box12112_15_gram28_run0Rows.map Grid.ofRows
private theorem box12112_15_gram28_run0_eq : (box12112_15_gram27_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_15_gram28_run0 := by decide +kernel

private theorem box12112_15_gram28_run : box12112_15_gram27_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_15_gram28_run0 :=
  box12112_15_gram28_run0_eq

private def box12112_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram28_run0 0 0 3 6 (-103999926729280) false).map Grid.toRows)
private def box12112_15_gram28_left : Option (Grid 12) := box12112_15_gram28_leftRows.map Grid.ofRows
private theorem box12112_15_gram28_left_eq : splitChild? row12112Orientation.signs box12112_15_gram28_run0 0 0 3 6 (-103999926729280) false = box12112_15_gram28_left := by decide +kernel

private def box12112_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram28_run0 0 0 3 6 (-103999926729280) true).map Grid.toRows)
private def box12112_15_gram28_right : Option (Grid 12) := box12112_15_gram28_rightRows.map Grid.ofRows
private theorem box12112_15_gram28_right_eq : splitChild? row12112Orientation.signs box12112_15_gram28_run0 0 0 3 6 (-103999926729280) true = box12112_15_gram28_right := by decide +kernel

private def box12112_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram28_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_15_gram29_run0 : Option (Grid 12) := box12112_15_gram29_run0Rows.map Grid.ofRows
private theorem box12112_15_gram29_run0_eq : (box12112_15_gram28_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_15_gram29_run0 := by decide +kernel

private theorem box12112_15_gram29_run : box12112_15_gram28_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_15_gram29_run0 :=
  box12112_15_gram29_run0_eq

private def box12112_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram29_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram29_left : Option (Grid 12) := box12112_15_gram29_leftRows.map Grid.ofRows
private theorem box12112_15_gram29_left_eq : splitChild? row12112Orientation.signs box12112_15_gram29_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram29_left := by decide +kernel

private def box12112_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram29_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram29_right : Option (Grid 12) := box12112_15_gram29_rightRows.map Grid.ofRows
private theorem box12112_15_gram29_right_eq : splitChild? row12112Orientation.signs box12112_15_gram29_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram29_right := by decide +kernel

private def box12112_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram29_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram30_run0 : Option (Grid 12) := box12112_15_gram30_run0Rows.map Grid.ofRows
private theorem box12112_15_gram30_run0_eq : (box12112_15_gram29_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram30_run0 := by decide +kernel

private theorem box12112_15_gram30_run : box12112_15_gram29_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram30_run0 :=
  box12112_15_gram30_run0_eq

private def box12112_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram30_run0 0 0 2 3 (43331292780582) false).map Grid.toRows)
private def box12112_15_gram30_left : Option (Grid 12) := box12112_15_gram30_leftRows.map Grid.ofRows
private theorem box12112_15_gram30_left_eq : splitChild? row12112Orientation.signs box12112_15_gram30_run0 0 0 2 3 (43331292780582) false = box12112_15_gram30_left := by decide +kernel

private def box12112_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram30_run0 0 0 2 3 (43331292780582) true).map Grid.toRows)
private def box12112_15_gram30_right : Option (Grid 12) := box12112_15_gram30_rightRows.map Grid.ofRows
private theorem box12112_15_gram30_right_eq : splitChild? row12112Orientation.signs box12112_15_gram30_run0 0 0 2 3 (43331292780582) true = box12112_15_gram30_right := by decide +kernel

private def box12112_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram30_left.bind (run row12112Orientation.signs 13 0x9286928595639362863265326398936292879286728353828632))).map Grid.toRows)
private def box12112_15_gram31_run0 : Option (Grid 12) := box12112_15_gram31_run0Rows.map Grid.ofRows
private theorem box12112_15_gram31_run0_eq : (box12112_15_gram30_left.bind (run row12112Orientation.signs 13 0x9286928595639362863265326398936292879286728353828632)) = box12112_15_gram31_run0 := by decide +kernel

private theorem box12112_15_gram31_run : box12112_15_gram30_left.bind (run row12112Orientation.signs 13 0x9286928595639362863265326398936292879286728353828632) = box12112_15_gram31_run0 :=
  box12112_15_gram31_run0_eq

def box12112_15_gram31 : Tree 12 := .close 13 0x9286928595639362863265326398936292879286728353828632
private theorem box12112_15_gram31_checked : box12112_15_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram31_run (by decide +kernel)

private def box12112_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram30_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130))).map Grid.toRows)
private def box12112_15_gram32_run0 : Option (Grid 12) := box12112_15_gram32_run0Rows.map Grid.ofRows
private theorem box12112_15_gram32_run0_eq : (box12112_15_gram30_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130)) = box12112_15_gram32_run0 := by decide +kernel

private theorem box12112_15_gram32_run : box12112_15_gram30_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130) = box12112_15_gram32_run0 :=
  box12112_15_gram32_run0_eq

def box12112_15_gram32 : Tree 12 := .close 8 0x20877296928676837283863292712130
private theorem box12112_15_gram32_checked : box12112_15_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram32_run (by decide +kernel)

def box12112_15_gram30 : Tree 12 := .split 1 0x7283 2 3 (43331292780582) box12112_15_gram31 box12112_15_gram32
private theorem box12112_15_gram30_checked : box12112_15_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram30_run box12112_15_gram30_left_eq box12112_15_gram30_right_eq box12112_15_gram31_checked box12112_15_gram32_checked

private theorem box12112_15_gram33_run : box12112_15_gram29_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram29_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram29_right

private def box12112_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram29_right 0 0 2 3 (43331292780582) false).map Grid.toRows)
private def box12112_15_gram33_left : Option (Grid 12) := box12112_15_gram33_leftRows.map Grid.ofRows
private theorem box12112_15_gram33_left_eq : splitChild? row12112Orientation.signs box12112_15_gram29_right 0 0 2 3 (43331292780582) false = box12112_15_gram33_left := by decide +kernel

private def box12112_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram29_right 0 0 2 3 (43331292780582) true).map Grid.toRows)
private def box12112_15_gram33_right : Option (Grid 12) := box12112_15_gram33_rightRows.map Grid.ofRows
private theorem box12112_15_gram33_right_eq : splitChild? row12112Orientation.signs box12112_15_gram29_right 0 0 2 3 (43331292780582) true = box12112_15_gram33_right := by decide +kernel

private def box12112_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram33_left.bind (run row12112Orientation.signs 11 0x82969276768386326398928393629287928672838632))).map Grid.toRows)
private def box12112_15_gram34_run0 : Option (Grid 12) := box12112_15_gram34_run0Rows.map Grid.ofRows
private theorem box12112_15_gram34_run0_eq : (box12112_15_gram33_left.bind (run row12112Orientation.signs 11 0x82969276768386326398928393629287928672838632)) = box12112_15_gram34_run0 := by decide +kernel

private theorem box12112_15_gram34_run : box12112_15_gram33_left.bind (run row12112Orientation.signs 11 0x82969276768386326398928393629287928672838632) = box12112_15_gram34_run0 :=
  box12112_15_gram34_run0_eq

def box12112_15_gram34 : Tree 12 := .close 11 0x82969276768386326398928393629287928672838632
private theorem box12112_15_gram34_checked : box12112_15_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram34_run (by decide +kernel)

private def box12112_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram33_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130))).map Grid.toRows)
private def box12112_15_gram35_run0 : Option (Grid 12) := box12112_15_gram35_run0Rows.map Grid.ofRows
private theorem box12112_15_gram35_run0_eq : (box12112_15_gram33_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130)) = box12112_15_gram35_run0 := by decide +kernel

private theorem box12112_15_gram35_run : box12112_15_gram33_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130) = box12112_15_gram35_run0 :=
  box12112_15_gram35_run0_eq

def box12112_15_gram35 : Tree 12 := .close 8 0x82969283936292719286728386322130
private theorem box12112_15_gram35_checked : box12112_15_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram35_run (by decide +kernel)

def box12112_15_gram33 : Tree 12 := .split 0 0x0 2 3 (43331292780582) box12112_15_gram34 box12112_15_gram35
private theorem box12112_15_gram33_checked : box12112_15_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram33_run box12112_15_gram33_left_eq box12112_15_gram33_right_eq box12112_15_gram34_checked box12112_15_gram35_checked

def box12112_15_gram29 : Tree 12 := .split 1 0x8673 2 8 (-91084123580941) box12112_15_gram30 box12112_15_gram33
private theorem box12112_15_gram29_checked : box12112_15_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram29_run box12112_15_gram29_left_eq box12112_15_gram29_right_eq box12112_15_gram30_checked box12112_15_gram33_checked

private def box12112_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram28_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_15_gram36_run0 : Option (Grid 12) := box12112_15_gram36_run0Rows.map Grid.ofRows
private theorem box12112_15_gram36_run0_eq : (box12112_15_gram28_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_15_gram36_run0 := by decide +kernel

private theorem box12112_15_gram36_run : box12112_15_gram28_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_15_gram36_run0 :=
  box12112_15_gram36_run0_eq

private def box12112_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram36_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram36_left : Option (Grid 12) := box12112_15_gram36_leftRows.map Grid.ofRows
private theorem box12112_15_gram36_left_eq : splitChild? row12112Orientation.signs box12112_15_gram36_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram36_left := by decide +kernel

private def box12112_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram36_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram36_right : Option (Grid 12) := box12112_15_gram36_rightRows.map Grid.ofRows
private theorem box12112_15_gram36_right_eq : splitChild? row12112Orientation.signs box12112_15_gram36_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram36_right := by decide +kernel

private theorem box12112_15_gram37_run : box12112_15_gram36_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram36_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram36_left

private def box12112_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram36_left 0 0 2 3 (43331292780582) false).map Grid.toRows)
private def box12112_15_gram37_left : Option (Grid 12) := box12112_15_gram37_leftRows.map Grid.ofRows
private theorem box12112_15_gram37_left_eq : splitChild? row12112Orientation.signs box12112_15_gram36_left 0 0 2 3 (43331292780582) false = box12112_15_gram37_left := by decide +kernel

private def box12112_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram36_left 0 0 2 3 (43331292780582) true).map Grid.toRows)
private def box12112_15_gram37_right : Option (Grid 12) := box12112_15_gram37_rightRows.map Grid.ofRows
private theorem box12112_15_gram37_right_eq : splitChild? row12112Orientation.signs box12112_15_gram36_left 0 0 2 3 (43331292780582) true = box12112_15_gram37_right := by decide +kernel

private def box12112_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram37_left.bind (run row12112Orientation.signs 3 0x928772835382))).map Grid.toRows)
private def box12112_15_gram38_run0 : Option (Grid 12) := box12112_15_gram38_run0Rows.map Grid.ofRows
private theorem box12112_15_gram38_run0_eq : (box12112_15_gram37_left.bind (run row12112Orientation.signs 3 0x928772835382)) = box12112_15_gram38_run0 := by decide +kernel

private theorem box12112_15_gram38_run : box12112_15_gram37_left.bind (run row12112Orientation.signs 3 0x928772835382) = box12112_15_gram38_run0 :=
  box12112_15_gram38_run0_eq

private def box12112_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram38_run0 0 0 3 6 (-92048261455309) false).map Grid.toRows)
private def box12112_15_gram38_left : Option (Grid 12) := box12112_15_gram38_leftRows.map Grid.ofRows
private theorem box12112_15_gram38_left_eq : splitChild? row12112Orientation.signs box12112_15_gram38_run0 0 0 3 6 (-92048261455309) false = box12112_15_gram38_left := by decide +kernel

private def box12112_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram38_run0 0 0 3 6 (-92048261455309) true).map Grid.toRows)
private def box12112_15_gram38_right : Option (Grid 12) := box12112_15_gram38_rightRows.map Grid.ofRows
private theorem box12112_15_gram38_right_eq : splitChild? row12112Orientation.signs box12112_15_gram38_run0 0 0 3 6 (-92048261455309) true = box12112_15_gram38_right := by decide +kernel

private def box12112_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram38_left.bind (run row12112Orientation.signs 9 0x829692859563936263989286936286326532))).map Grid.toRows)
private def box12112_15_gram39_run0 : Option (Grid 12) := box12112_15_gram39_run0Rows.map Grid.ofRows
private theorem box12112_15_gram39_run0_eq : (box12112_15_gram38_left.bind (run row12112Orientation.signs 9 0x829692859563936263989286936286326532)) = box12112_15_gram39_run0 := by decide +kernel

private theorem box12112_15_gram39_run : box12112_15_gram38_left.bind (run row12112Orientation.signs 9 0x829692859563936263989286936286326532) = box12112_15_gram39_run0 :=
  box12112_15_gram39_run0_eq

def box12112_15_gram39 : Tree 12 := .close 9 0x829692859563936263989286936286326532
private theorem box12112_15_gram39_checked : box12112_15_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram39_run (by decide +kernel)

private theorem box12112_15_gram40_run : box12112_15_gram38_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram38_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram38_right

private def box12112_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram38_right 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram40_left : Option (Grid 12) := box12112_15_gram40_leftRows.map Grid.ofRows
private theorem box12112_15_gram40_left_eq : splitChild? row12112Orientation.signs box12112_15_gram38_right 0 0 2 8 (-102650048262245) false = box12112_15_gram40_left := by decide +kernel

private def box12112_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram38_right 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram40_right : Option (Grid 12) := box12112_15_gram40_rightRows.map Grid.ofRows
private theorem box12112_15_gram40_right_eq : splitChild? row12112Orientation.signs box12112_15_gram38_right 0 0 2 8 (-102650048262245) true = box12112_15_gram40_right := by decide +kernel

private def box12112_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram40_left.bind (run row12112Orientation.signs 8 0x92869276928576837283956365828632))).map Grid.toRows)
private def box12112_15_gram41_run0 : Option (Grid 12) := box12112_15_gram41_run0Rows.map Grid.ofRows
private theorem box12112_15_gram41_run0_eq : (box12112_15_gram40_left.bind (run row12112Orientation.signs 8 0x92869276928576837283956365828632)) = box12112_15_gram41_run0 := by decide +kernel

private theorem box12112_15_gram41_run : box12112_15_gram40_left.bind (run row12112Orientation.signs 8 0x92869276928576837283956365828632) = box12112_15_gram41_run0 :=
  box12112_15_gram41_run0_eq

def box12112_15_gram41 : Tree 12 := .close 8 0x92869276928576837283956365828632
private theorem box12112_15_gram41_checked : box12112_15_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram41_run (by decide +kernel)

private def box12112_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram40_right.bind (run row12112Orientation.signs 7 0x8296927692857683956365828632))).map Grid.toRows)
private def box12112_15_gram42_run0 : Option (Grid 12) := box12112_15_gram42_run0Rows.map Grid.ofRows
private theorem box12112_15_gram42_run0_eq : (box12112_15_gram40_right.bind (run row12112Orientation.signs 7 0x8296927692857683956365828632)) = box12112_15_gram42_run0 := by decide +kernel

private theorem box12112_15_gram42_run : box12112_15_gram40_right.bind (run row12112Orientation.signs 7 0x8296927692857683956365828632) = box12112_15_gram42_run0 :=
  box12112_15_gram42_run0_eq

def box12112_15_gram42 : Tree 12 := .close 7 0x8296927692857683956365828632
private theorem box12112_15_gram42_checked : box12112_15_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram42_run (by decide +kernel)

def box12112_15_gram40 : Tree 12 := .split 0 0x0 2 8 (-102650048262245) box12112_15_gram41 box12112_15_gram42
private theorem box12112_15_gram40_checked : box12112_15_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram40_run box12112_15_gram40_left_eq box12112_15_gram40_right_eq box12112_15_gram41_checked box12112_15_gram42_checked

def box12112_15_gram38 : Tree 12 := .split 3 0x928772835382 3 6 (-92048261455309) box12112_15_gram39 box12112_15_gram40
private theorem box12112_15_gram38_checked : box12112_15_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram38_run box12112_15_gram38_left_eq box12112_15_gram38_right_eq box12112_15_gram39_checked box12112_15_gram40_checked

private def box12112_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram37_right.bind (run row12112Orientation.signs 25 0x8296928595639562936265326398928692839362863263989286936286329271639893627132927192867283538286322130))).map Grid.toRows)
private def box12112_15_gram43_run0 : Option (Grid 12) := box12112_15_gram43_run0Rows.map Grid.ofRows
private theorem box12112_15_gram43_run0_eq : (box12112_15_gram37_right.bind (run row12112Orientation.signs 25 0x8296928595639562936265326398928692839362863263989286936286329271639893627132927192867283538286322130)) = box12112_15_gram43_run0 := by decide +kernel

private theorem box12112_15_gram43_run : box12112_15_gram37_right.bind (run row12112Orientation.signs 25 0x8296928595639562936265326398928692839362863263989286936286329271639893627132927192867283538286322130) = box12112_15_gram43_run0 :=
  box12112_15_gram43_run0_eq

def box12112_15_gram43 : Tree 12 := .close 25 0x8296928595639562936265326398928692839362863263989286936286329271639893627132927192867283538286322130
private theorem box12112_15_gram43_checked : box12112_15_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram43_run (by decide +kernel)

def box12112_15_gram37 : Tree 12 := .split 0 0x0 2 3 (43331292780582) box12112_15_gram38 box12112_15_gram43
private theorem box12112_15_gram37_checked : box12112_15_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram37_run box12112_15_gram37_left_eq box12112_15_gram37_right_eq box12112_15_gram38_checked box12112_15_gram43_checked

private def box12112_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram36_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_15_gram44_run0 : Option (Grid 12) := box12112_15_gram44_run0Rows.map Grid.ofRows
private theorem box12112_15_gram44_run0_eq : (box12112_15_gram36_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_15_gram44_run0 := by decide +kernel

private theorem box12112_15_gram44_run : box12112_15_gram36_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_15_gram44_run0 :=
  box12112_15_gram44_run0_eq

private def box12112_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram44_run0 0 0 2 3 (43331292780582) false).map Grid.toRows)
private def box12112_15_gram44_left : Option (Grid 12) := box12112_15_gram44_leftRows.map Grid.ofRows
private theorem box12112_15_gram44_left_eq : splitChild? row12112Orientation.signs box12112_15_gram44_run0 0 0 2 3 (43331292780582) false = box12112_15_gram44_left := by decide +kernel

private def box12112_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram44_run0 0 0 2 3 (43331292780582) true).map Grid.toRows)
private def box12112_15_gram44_right : Option (Grid 12) := box12112_15_gram44_rightRows.map Grid.ofRows
private theorem box12112_15_gram44_right_eq : splitChild? row12112Orientation.signs box12112_15_gram44_run0 0 0 2 3 (43331292780582) true = box12112_15_gram44_right := by decide +kernel

private def box12112_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram44_left.bind (run row12112Orientation.signs 32 0x86418431431061949184648343829182813261324281843142314031218043104210403143818132218081638153513251638632512050628652653261322130))).map Grid.toRows)
private def box12112_15_gram45_run0 : Option (Grid 12) := box12112_15_gram45_run0Rows.map Grid.ofRows
private theorem box12112_15_gram45_run0_eq : (box12112_15_gram44_left.bind (run row12112Orientation.signs 32 0x86418431431061949184648343829182813261324281843142314031218043104210403143818132218081638153513251638632512050628652653261322130)) = box12112_15_gram45_run0 := by decide +kernel

private theorem box12112_15_gram45_run : box12112_15_gram44_left.bind (run row12112Orientation.signs 32 0x86418431431061949184648343829182813261324281843142314031218043104210403143818132218081638153513251638632512050628652653261322130) = box12112_15_gram45_run0 :=
  box12112_15_gram45_run0_eq

def box12112_15_gram45 : Tree 12 := .close 32 0x86418431431061949184648343829182813261324281843142314031218043104210403143818132218081638153513251638632512050628652653261322130
private theorem box12112_15_gram45_checked : box12112_15_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram45_run (by decide +kernel)

private def box12112_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram44_right.bind (run row12112Orientation.signs 19 0x6194648291826452843242818431432143104210403143104031653261324381612081322130))).map Grid.toRows)
private def box12112_15_gram46_run0 : Option (Grid 12) := box12112_15_gram46_run0Rows.map Grid.ofRows
private theorem box12112_15_gram46_run0_eq : (box12112_15_gram44_right.bind (run row12112Orientation.signs 19 0x6194648291826452843242818431432143104210403143104031653261324381612081322130)) = box12112_15_gram46_run0 := by decide +kernel

private theorem box12112_15_gram46_run : box12112_15_gram44_right.bind (run row12112Orientation.signs 19 0x6194648291826452843242818431432143104210403143104031653261324381612081322130) = box12112_15_gram46_run0 :=
  box12112_15_gram46_run0_eq

def box12112_15_gram46 : Tree 12 := .close 19 0x6194648291826452843242818431432143104210403143104031653261324381612081322130
private theorem box12112_15_gram46_checked : box12112_15_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram46_run (by decide +kernel)

def box12112_15_gram44 : Tree 12 := .split 1 0x4285 2 3 (43331292780582) box12112_15_gram45 box12112_15_gram46
private theorem box12112_15_gram44_checked : box12112_15_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram44_run box12112_15_gram44_left_eq box12112_15_gram44_right_eq box12112_15_gram45_checked box12112_15_gram46_checked

def box12112_15_gram36 : Tree 12 := .split 2 0x86736130 2 8 (-91084123580941) box12112_15_gram37 box12112_15_gram44
private theorem box12112_15_gram36_checked : box12112_15_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram36_run box12112_15_gram36_left_eq box12112_15_gram36_right_eq box12112_15_gram37_checked box12112_15_gram44_checked

def box12112_15_gram28 : Tree 12 := .split 1 0x6032 3 6 (-103999926729280) box12112_15_gram29 box12112_15_gram36
private theorem box12112_15_gram28_checked : box12112_15_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram28_run box12112_15_gram28_left_eq box12112_15_gram28_right_eq box12112_15_gram29_checked box12112_15_gram36_checked

private def box12112_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram27_right.bind (run row12112Orientation.signs 8 0x32608673726386326532603221306320))).map Grid.toRows)
private def box12112_15_gram47_run0 : Option (Grid 12) := box12112_15_gram47_run0Rows.map Grid.ofRows
private theorem box12112_15_gram47_run0_eq : (box12112_15_gram27_right.bind (run row12112Orientation.signs 8 0x32608673726386326532603221306320)) = box12112_15_gram47_run0 := by decide +kernel

private theorem box12112_15_gram47_run : box12112_15_gram27_right.bind (run row12112Orientation.signs 8 0x32608673726386326532603221306320) = box12112_15_gram47_run0 :=
  box12112_15_gram47_run0_eq

private def box12112_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram47_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram47_left : Option (Grid 12) := box12112_15_gram47_leftRows.map Grid.ofRows
private theorem box12112_15_gram47_left_eq : splitChild? row12112Orientation.signs box12112_15_gram47_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram47_left := by decide +kernel

private def box12112_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram47_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram47_right : Option (Grid 12) := box12112_15_gram47_rightRows.map Grid.ofRows
private theorem box12112_15_gram47_right_eq : splitChild? row12112Orientation.signs box12112_15_gram47_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram47_right := by decide +kernel

private def box12112_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram47_left.bind (run row12112Orientation.signs 12 0x927692857683956365929582937295629271928672838632))).map Grid.toRows)
private def box12112_15_gram48_run0 : Option (Grid 12) := box12112_15_gram48_run0Rows.map Grid.ofRows
private theorem box12112_15_gram48_run0_eq : (box12112_15_gram47_left.bind (run row12112Orientation.signs 12 0x927692857683956365929582937295629271928672838632)) = box12112_15_gram48_run0 := by decide +kernel

private theorem box12112_15_gram48_run : box12112_15_gram47_left.bind (run row12112Orientation.signs 12 0x927692857683956365929582937295629271928672838632) = box12112_15_gram48_run0 :=
  box12112_15_gram48_run0_eq

def box12112_15_gram48 : Tree 12 := .close 12 0x927692857683956365929582937295629271928672838632
private theorem box12112_15_gram48_checked : box12112_15_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram48_run (by decide +kernel)

private def box12112_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram47_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_15_gram49_run0 : Option (Grid 12) := box12112_15_gram49_run0Rows.map Grid.ofRows
private theorem box12112_15_gram49_run0_eq : (box12112_15_gram47_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_15_gram49_run0 := by decide +kernel

private theorem box12112_15_gram49_run : box12112_15_gram47_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_15_gram49_run0 :=
  box12112_15_gram49_run0_eq

private def box12112_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram49_run0 0 0 2 3 (84220905983436) false).map Grid.toRows)
private def box12112_15_gram49_left : Option (Grid 12) := box12112_15_gram49_leftRows.map Grid.ofRows
private theorem box12112_15_gram49_left_eq : splitChild? row12112Orientation.signs box12112_15_gram49_run0 0 0 2 3 (84220905983436) false = box12112_15_gram49_left := by decide +kernel

private def box12112_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram49_run0 0 0 2 3 (84220905983436) true).map Grid.toRows)
private def box12112_15_gram49_right : Option (Grid 12) := box12112_15_gram49_rightRows.map Grid.ofRows
private theorem box12112_15_gram49_right_eq : splitChild? row12112Orientation.signs box12112_15_gram49_run0 0 0 2 3 (84220905983436) true = box12112_15_gram49_right := by decide +kernel

private def box12112_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram49_left.bind (run row12112Orientation.signs 14 0x92869276928576837283956286328296927172837183918281322130))).map Grid.toRows)
private def box12112_15_gram50_run0 : Option (Grid 12) := box12112_15_gram50_run0Rows.map Grid.ofRows
private theorem box12112_15_gram50_run0_eq : (box12112_15_gram49_left.bind (run row12112Orientation.signs 14 0x92869276928576837283956286328296927172837183918281322130)) = box12112_15_gram50_run0 := by decide +kernel

private theorem box12112_15_gram50_run : box12112_15_gram49_left.bind (run row12112Orientation.signs 14 0x92869276928576837283956286328296927172837183918281322130) = box12112_15_gram50_run0 :=
  box12112_15_gram50_run0_eq

def box12112_15_gram50 : Tree 12 := .close 14 0x92869276928576837283956286328296927172837183918281322130
private theorem box12112_15_gram50_checked : box12112_15_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram50_run (by decide +kernel)

private def box12112_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram49_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_15_gram51_run0 : Option (Grid 12) := box12112_15_gram51_run0Rows.map Grid.ofRows
private theorem box12112_15_gram51_run0_eq : (box12112_15_gram49_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_15_gram51_run0 := by decide +kernel

private theorem box12112_15_gram51_run : box12112_15_gram49_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_15_gram51_run0 :=
  box12112_15_gram51_run0_eq

def box12112_15_gram51 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_15_gram51_checked : box12112_15_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram51_run (by decide +kernel)

def box12112_15_gram49 : Tree 12 := .split 1 0x7283 2 3 (84220905983436) box12112_15_gram50 box12112_15_gram51
private theorem box12112_15_gram49_checked : box12112_15_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram49_run box12112_15_gram49_left_eq box12112_15_gram49_right_eq box12112_15_gram50_checked box12112_15_gram51_checked

def box12112_15_gram47 : Tree 12 := .split 8 0x32608673726386326532603221306320 2 8 (-91084123580941) box12112_15_gram48 box12112_15_gram49
private theorem box12112_15_gram47_checked : box12112_15_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram47_run box12112_15_gram47_left_eq box12112_15_gram47_right_eq box12112_15_gram48_checked box12112_15_gram49_checked

def box12112_15_gram27 : Tree 12 := .split 0 0x0 2 3 (64974010068044) box12112_15_gram28 box12112_15_gram47
private theorem box12112_15_gram27_checked : box12112_15_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram27_run box12112_15_gram27_left_eq box12112_15_gram27_right_eq box12112_15_gram28_checked box12112_15_gram47_checked

private def box12112_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram26_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_15_gram52_run0 : Option (Grid 12) := box12112_15_gram52_run0Rows.map Grid.ofRows
private theorem box12112_15_gram52_run0_eq : (box12112_15_gram26_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_15_gram52_run0 := by decide +kernel

private theorem box12112_15_gram52_run : box12112_15_gram26_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_15_gram52_run0 :=
  box12112_15_gram52_run0_eq

private def box12112_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram52_run0 0 0 2 3 (64974010068044) false).map Grid.toRows)
private def box12112_15_gram52_left : Option (Grid 12) := box12112_15_gram52_leftRows.map Grid.ofRows
private theorem box12112_15_gram52_left_eq : splitChild? row12112Orientation.signs box12112_15_gram52_run0 0 0 2 3 (64974010068044) false = box12112_15_gram52_left := by decide +kernel

private def box12112_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram52_run0 0 0 2 3 (64974010068044) true).map Grid.toRows)
private def box12112_15_gram52_right : Option (Grid 12) := box12112_15_gram52_rightRows.map Grid.ofRows
private theorem box12112_15_gram52_right_eq : splitChild? row12112Orientation.signs box12112_15_gram52_run0 0 0 2 3 (64974010068044) true = box12112_15_gram52_right := by decide +kernel

private def box12112_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram52_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_15_gram53_run0 : Option (Grid 12) := box12112_15_gram53_run0Rows.map Grid.ofRows
private theorem box12112_15_gram53_run0_eq : (box12112_15_gram52_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_15_gram53_run0 := by decide +kernel

private theorem box12112_15_gram53_run : box12112_15_gram52_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_15_gram53_run0 :=
  box12112_15_gram53_run0_eq

private def box12112_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram53_run0 0 0 3 6 (-103999926729280) false).map Grid.toRows)
private def box12112_15_gram53_left : Option (Grid 12) := box12112_15_gram53_leftRows.map Grid.ofRows
private theorem box12112_15_gram53_left_eq : splitChild? row12112Orientation.signs box12112_15_gram53_run0 0 0 3 6 (-103999926729280) false = box12112_15_gram53_left := by decide +kernel

private def box12112_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram53_run0 0 0 3 6 (-103999926729280) true).map Grid.toRows)
private def box12112_15_gram53_right : Option (Grid 12) := box12112_15_gram53_rightRows.map Grid.ofRows
private theorem box12112_15_gram53_right_eq : splitChild? row12112Orientation.signs box12112_15_gram53_run0 0 0 3 6 (-103999926729280) true = box12112_15_gram53_right := by decide +kernel

private def box12112_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram53_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_15_gram54_run0 : Option (Grid 12) := box12112_15_gram54_run0Rows.map Grid.ofRows
private theorem box12112_15_gram54_run0_eq : (box12112_15_gram53_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_15_gram54_run0 := by decide +kernel

private theorem box12112_15_gram54_run : box12112_15_gram53_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_15_gram54_run0 :=
  box12112_15_gram54_run0_eq

private def box12112_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram54_run0 0 0 2 8 (-44820424855727) false).map Grid.toRows)
private def box12112_15_gram54_left : Option (Grid 12) := box12112_15_gram54_leftRows.map Grid.ofRows
private theorem box12112_15_gram54_left_eq : splitChild? row12112Orientation.signs box12112_15_gram54_run0 0 0 2 8 (-44820424855727) false = box12112_15_gram54_left := by decide +kernel

private def box12112_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram54_run0 0 0 2 8 (-44820424855727) true).map Grid.toRows)
private def box12112_15_gram54_right : Option (Grid 12) := box12112_15_gram54_rightRows.map Grid.ofRows
private theorem box12112_15_gram54_right_eq : splitChild? row12112Orientation.signs box12112_15_gram54_run0 0 0 2 8 (-44820424855727) true = box12112_15_gram54_right := by decide +kernel

private theorem box12112_15_gram55_run : box12112_15_gram54_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram54_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram54_left

private def box12112_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram54_left 0 0 2 3 (43331292780582) false).map Grid.toRows)
private def box12112_15_gram55_left : Option (Grid 12) := box12112_15_gram55_leftRows.map Grid.ofRows
private theorem box12112_15_gram55_left_eq : splitChild? row12112Orientation.signs box12112_15_gram54_left 0 0 2 3 (43331292780582) false = box12112_15_gram55_left := by decide +kernel

private def box12112_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram54_left 0 0 2 3 (43331292780582) true).map Grid.toRows)
private def box12112_15_gram55_right : Option (Grid 12) := box12112_15_gram55_rightRows.map Grid.ofRows
private theorem box12112_15_gram55_right_eq : splitChild? row12112Orientation.signs box12112_15_gram54_left 0 0 2 3 (43331292780582) true = box12112_15_gram55_right := by decide +kernel

private def box12112_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram55_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283936281322180928792867283865286326532813280322130))).map Grid.toRows)
private def box12112_15_gram56_run0 : Option (Grid 12) := box12112_15_gram56_run0Rows.map Grid.ofRows
private theorem box12112_15_gram56_run0_eq : (box12112_15_gram55_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283936281322180928792867283865286326532813280322130)) = box12112_15_gram56_run0 := by decide +kernel

private theorem box12112_15_gram56_run : box12112_15_gram55_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283936281322180928792867283865286326532813280322130) = box12112_15_gram56_run0 :=
  box12112_15_gram56_run0_eq

def box12112_15_gram56 : Tree 12 := .close 18 0x843184214321218042989283936281322180928792867283865286326532813280322130
private theorem box12112_15_gram56_checked : box12112_15_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram56_run (by decide +kernel)

private def box12112_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_15_gram57_run0 : Option (Grid 12) := box12112_15_gram57_run0Rows.map Grid.ofRows
private theorem box12112_15_gram57_run0_eq : (box12112_15_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_15_gram57_run0 := by decide +kernel

private theorem box12112_15_gram57_run : box12112_15_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_15_gram57_run0 :=
  box12112_15_gram57_run0_eq

def box12112_15_gram57 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_15_gram57_checked : box12112_15_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram57_run (by decide +kernel)

def box12112_15_gram55 : Tree 12 := .split 0 0x0 2 3 (43331292780582) box12112_15_gram56 box12112_15_gram57
private theorem box12112_15_gram55_checked : box12112_15_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram55_run box12112_15_gram55_left_eq box12112_15_gram55_right_eq box12112_15_gram56_checked box12112_15_gram57_checked

private def box12112_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram54_right.bind (run row12112Orientation.signs 32 0x43989382843243214310429893b6b9624031928643b5b2839283b8738692b5825498b38792869375b283b87386929582b832b387b2969283b873b832b387b296928693759283b87386929582b832b387b296928693759283b873869295829362b832b3879283b873b832b375937575839582b562753292854285728365825382))).map Grid.toRows)
private def box12112_15_gram58_run0 : Option (Grid 12) := box12112_15_gram58_run0Rows.map Grid.ofRows
private theorem box12112_15_gram58_run0_eq : (box12112_15_gram54_right.bind (run row12112Orientation.signs 32 0x43989382843243214310429893b6b9624031928643b5b2839283b8738692b5825498b38792869375b283b87386929582b832b387b2969283b873b832b387b296928693759283b87386929582b832b387b296928693759283b873869295829362b832b3879283b873b832b375937575839582b562753292854285728365825382)) = box12112_15_gram58_run0 := by decide +kernel

private def box12112_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram58_run0.bind (run row12112Orientation.signs 32 0x43989382843243214310429893b6b9624031928643b5b2839283b8738692b5825498b38792869375b283b87386929582b832b387b2969283b873b832b387b296))).map Grid.toRows)
private def box12112_15_gram58_run32 : Option (Grid 12) := box12112_15_gram58_run32Rows.map Grid.ofRows
private theorem box12112_15_gram58_run32_eq : (box12112_15_gram58_run0.bind (run row12112Orientation.signs 32 0x43989382843243214310429893b6b9624031928643b5b2839283b8738692b5825498b38792869375b283b87386929582b832b387b2969283b873b832b387b296)) = box12112_15_gram58_run32 := by decide +kernel

private theorem box12112_15_gram58_run : box12112_15_gram54_right.bind (run row12112Orientation.signs 64 0x43989382843243214310429893b6b9624031928643b5b2839283b8738692b5825498b38792869375b283b87386929582b832b387b2969283b873b832b387b296928693759283b87386929582b832b387b296928693759283b873869295829362b832b3879283b873b832b375937575839582b562753292854285728365825382) = box12112_15_gram58_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x43989382843243214310429893b6b9624031928643b5b2839283b8738692b5825498b38792869375b283b87386929582b832b387b2969283b873b832b387b296928693759283b87386929582b832b387b296928693759283b873869295829362b832b3879283b873b832b375937575839582b562753292854285728365825382 box12112_15_gram58_run0_eq (box12112_15_gram58_run32_eq)

def box12112_15_gram58 : Tree 12 := .close 64 0x43989382843243214310429893b6b9624031928643b5b2839283b8738692b5825498b38792869375b283b87386929582b832b387b2969283b873b832b387b296928693759283b87386929582b832b387b296928693759283b873869295829362b832b3879283b873b832b375937575839582b562753292854285728365825382
private theorem box12112_15_gram58_checked : box12112_15_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram58_run (by decide +kernel)

def box12112_15_gram54 : Tree 12 := .split 1 0xb263 2 8 (-44820424855727) box12112_15_gram55 box12112_15_gram58
private theorem box12112_15_gram54_checked : box12112_15_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram54_run box12112_15_gram54_left_eq box12112_15_gram54_right_eq box12112_15_gram55_checked box12112_15_gram58_checked

private def box12112_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram53_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_15_gram59_run0 : Option (Grid 12) := box12112_15_gram59_run0Rows.map Grid.ofRows
private theorem box12112_15_gram59_run0_eq : (box12112_15_gram53_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_15_gram59_run0 := by decide +kernel

private theorem box12112_15_gram59_run : box12112_15_gram53_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_15_gram59_run0 :=
  box12112_15_gram59_run0_eq

private def box12112_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram59_run0 0 0 2 8 (-44820424855727) false).map Grid.toRows)
private def box12112_15_gram59_left : Option (Grid 12) := box12112_15_gram59_leftRows.map Grid.ofRows
private theorem box12112_15_gram59_left_eq : splitChild? row12112Orientation.signs box12112_15_gram59_run0 0 0 2 8 (-44820424855727) false = box12112_15_gram59_left := by decide +kernel

private def box12112_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram59_run0 0 0 2 8 (-44820424855727) true).map Grid.toRows)
private def box12112_15_gram59_right : Option (Grid 12) := box12112_15_gram59_rightRows.map Grid.ofRows
private theorem box12112_15_gram59_right_eq : splitChild? row12112Orientation.signs box12112_15_gram59_run0 0 0 2 8 (-44820424855727) true = box12112_15_gram59_right := by decide +kernel

private def box12112_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram59_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_15_gram60_run0 : Option (Grid 12) := box12112_15_gram60_run0Rows.map Grid.ofRows
private theorem box12112_15_gram60_run0_eq : (box12112_15_gram59_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_15_gram60_run0 := by decide +kernel

private theorem box12112_15_gram60_run : box12112_15_gram59_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_15_gram60_run0 :=
  box12112_15_gram60_run0_eq

private def box12112_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram60_run0 0 0 2 3 (43331292780582) false).map Grid.toRows)
private def box12112_15_gram60_left : Option (Grid 12) := box12112_15_gram60_leftRows.map Grid.ofRows
private theorem box12112_15_gram60_left_eq : splitChild? row12112Orientation.signs box12112_15_gram60_run0 0 0 2 3 (43331292780582) false = box12112_15_gram60_left := by decide +kernel

private def box12112_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram60_run0 0 0 2 3 (43331292780582) true).map Grid.toRows)
private def box12112_15_gram60_right : Option (Grid 12) := box12112_15_gram60_rightRows.map Grid.ofRows
private theorem box12112_15_gram60_right_eq : splitChild? row12112Orientation.signs box12112_15_gram60_run0 0 0 2 3 (43331292780582) true = box12112_15_gram60_right := by decide +kernel

private def box12112_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130))).map Grid.toRows)
private def box12112_15_gram61_run0 : Option (Grid 12) := box12112_15_gram61_run0Rows.map Grid.ofRows
private theorem box12112_15_gram61_run0_eq : (box12112_15_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130)) = box12112_15_gram61_run0 := by decide +kernel

private theorem box12112_15_gram61_run : box12112_15_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130) = box12112_15_gram61_run0 :=
  box12112_15_gram61_run0_eq

def box12112_15_gram61 : Tree 12 := .close 13 0x4321429842859283438184212180429893869286863281322130
private theorem box12112_15_gram61_checked : box12112_15_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram61_run (by decide +kernel)

private def box12112_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_15_gram62_run0 : Option (Grid 12) := box12112_15_gram62_run0Rows.map Grid.ofRows
private theorem box12112_15_gram62_run0_eq : (box12112_15_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_15_gram62_run0 := by decide +kernel

private theorem box12112_15_gram62_run : box12112_15_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_15_gram62_run0 :=
  box12112_15_gram62_run0_eq

def box12112_15_gram62 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_15_gram62_checked : box12112_15_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram62_run (by decide +kernel)

def box12112_15_gram60 : Tree 12 := .split 1 0x8652 2 3 (43331292780582) box12112_15_gram61 box12112_15_gram62
private theorem box12112_15_gram60_checked : box12112_15_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram60_run box12112_15_gram60_left_eq box12112_15_gram60_right_eq box12112_15_gram61_checked box12112_15_gram62_checked

private def box12112_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram59_right.bind (run row12112Orientation.signs 18 0x843184214321218081324298819391839382936292839375756292854285768372836582))).map Grid.toRows)
private def box12112_15_gram63_run0 : Option (Grid 12) := box12112_15_gram63_run0Rows.map Grid.ofRows
private theorem box12112_15_gram63_run0_eq : (box12112_15_gram59_right.bind (run row12112Orientation.signs 18 0x843184214321218081324298819391839382936292839375756292854285768372836582)) = box12112_15_gram63_run0 := by decide +kernel

private theorem box12112_15_gram63_run : box12112_15_gram59_right.bind (run row12112Orientation.signs 18 0x843184214321218081324298819391839382936292839375756292854285768372836582) = box12112_15_gram63_run0 :=
  box12112_15_gram63_run0_eq

def box12112_15_gram63 : Tree 12 := .close 18 0x843184214321218081324298819391839382936292839375756292854285768372836582
private theorem box12112_15_gram63_checked : box12112_15_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram63_run (by decide +kernel)

def box12112_15_gram59 : Tree 12 := .split 1 0x6532 2 8 (-44820424855727) box12112_15_gram60 box12112_15_gram63
private theorem box12112_15_gram59_checked : box12112_15_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram59_run box12112_15_gram59_left_eq box12112_15_gram59_right_eq box12112_15_gram60_checked box12112_15_gram63_checked

def box12112_15_gram53 : Tree 12 := .split 1 0x2130 3 6 (-103999926729280) box12112_15_gram54 box12112_15_gram59
private theorem box12112_15_gram53_checked : box12112_15_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram53_run box12112_15_gram53_left_eq box12112_15_gram53_right_eq box12112_15_gram54_checked box12112_15_gram59_checked

private def box12112_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram52_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032))).map Grid.toRows)
private def box12112_15_gram64_run0 : Option (Grid 12) := box12112_15_gram64_run0Rows.map Grid.ofRows
private theorem box12112_15_gram64_run0_eq : (box12112_15_gram52_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032)) = box12112_15_gram64_run0 := by decide +kernel

private theorem box12112_15_gram64_run : box12112_15_gram52_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032) = box12112_15_gram64_run0 :=
  box12112_15_gram64_run0_eq

private def box12112_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram64_run0 0 0 2 8 (-44820424855727) false).map Grid.toRows)
private def box12112_15_gram64_left : Option (Grid 12) := box12112_15_gram64_leftRows.map Grid.ofRows
private theorem box12112_15_gram64_left_eq : splitChild? row12112Orientation.signs box12112_15_gram64_run0 0 0 2 8 (-44820424855727) false = box12112_15_gram64_left := by decide +kernel

private def box12112_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram64_run0 0 0 2 8 (-44820424855727) true).map Grid.toRows)
private def box12112_15_gram64_right : Option (Grid 12) := box12112_15_gram64_rightRows.map Grid.ofRows
private theorem box12112_15_gram64_right_eq : splitChild? row12112Orientation.signs box12112_15_gram64_run0 0 0 2 8 (-44820424855727) true = box12112_15_gram64_right := by decide +kernel

private def box12112_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram64_left.bind (run row12112Orientation.signs 8 0x20414231403143214285438184218132))).map Grid.toRows)
private def box12112_15_gram65_run0 : Option (Grid 12) := box12112_15_gram65_run0Rows.map Grid.ofRows
private theorem box12112_15_gram65_run0_eq : (box12112_15_gram64_left.bind (run row12112Orientation.signs 8 0x20414231403143214285438184218132)) = box12112_15_gram65_run0 := by decide +kernel

private theorem box12112_15_gram65_run : box12112_15_gram64_left.bind (run row12112Orientation.signs 8 0x20414231403143214285438184218132) = box12112_15_gram65_run0 :=
  box12112_15_gram65_run0_eq

def box12112_15_gram65 : Tree 12 := .close 8 0x20414231403143214285438184218132
private theorem box12112_15_gram65_checked : box12112_15_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram65_run (by decide +kernel)

private def box12112_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram64_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_15_gram66_run0 : Option (Grid 12) := box12112_15_gram66_run0Rows.map Grid.ofRows
private theorem box12112_15_gram66_run0_eq : (box12112_15_gram64_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_15_gram66_run0 := by decide +kernel

private theorem box12112_15_gram66_run : box12112_15_gram64_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_15_gram66_run0 :=
  box12112_15_gram66_run0_eq

def box12112_15_gram66 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_15_gram66_checked : box12112_15_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram66_run (by decide +kernel)

def box12112_15_gram64 : Tree 12 := .split 6 0x421032602130603232606032 2 8 (-44820424855727) box12112_15_gram65 box12112_15_gram66
private theorem box12112_15_gram64_checked : box12112_15_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram64_run box12112_15_gram64_left_eq box12112_15_gram64_right_eq box12112_15_gram65_checked box12112_15_gram66_checked

def box12112_15_gram52 : Tree 12 := .split 1 0x4285 2 3 (64974010068044) box12112_15_gram53 box12112_15_gram64
private theorem box12112_15_gram52_checked : box12112_15_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram52_run box12112_15_gram52_left_eq box12112_15_gram52_right_eq box12112_15_gram53_checked box12112_15_gram64_checked

def box12112_15_gram26 : Tree 12 := .split 1 0x7263 2 8 (-67952274218334) box12112_15_gram27 box12112_15_gram52
private theorem box12112_15_gram26_checked : box12112_15_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram26_run box12112_15_gram26_left_eq box12112_15_gram26_right_eq box12112_15_gram27_checked box12112_15_gram52_checked

def box12112_15_gram20 : Tree 12 := .split 0 0x0 3 6 (-127903257277222) box12112_15_gram21 box12112_15_gram26
private theorem box12112_15_gram20_checked : box12112_15_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram20_run box12112_15_gram20_left_eq box12112_15_gram20_right_eq box12112_15_gram21_checked box12112_15_gram26_checked

def box12112_15_gram2 : Tree 12 := .split 4 0x2130326060323260 2 8 (-114215972943548) box12112_15_gram3 box12112_15_gram20
theorem box12112_15_gram2_checked : box12112_15_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram2_run box12112_15_gram2_left_eq box12112_15_gram2_right_eq box12112_15_gram3_checked box12112_15_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
