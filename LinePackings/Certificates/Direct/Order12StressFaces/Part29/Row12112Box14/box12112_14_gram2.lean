module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260))).map Grid.toRows)
private def box12112_14_gram2_run0 : Option (Grid 12) := box12112_14_gram2_run0Rows.map Grid.ofRows
private theorem box12112_14_gram2_run0_eq : (box12112_14_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260)) = box12112_14_gram2_run0 := by decide +kernel

private theorem box12112_14_gram2_run : box12112_14_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260) = box12112_14_gram2_run0 :=
  box12112_14_gram2_run0_eq

private def box12112_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram2_run0 0 0 2 8 (-113852626956645) false).map Grid.toRows)
private def box12112_14_gram2_left : Option (Grid 12) := box12112_14_gram2_leftRows.map Grid.ofRows
private theorem box12112_14_gram2_left_eq : splitChild? row12112Orientation.signs box12112_14_gram2_run0 0 0 2 8 (-113852626956645) false = box12112_14_gram2_left := by decide +kernel

private def box12112_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram2_run0 0 0 2 8 (-113852626956645) true).map Grid.toRows)
private def box12112_14_gram2_right : Option (Grid 12) := box12112_14_gram2_rightRows.map Grid.ofRows
private theorem box12112_14_gram2_right_eq : splitChild? row12112Orientation.signs box12112_14_gram2_run0 0 0 2 8 (-113852626956645) true = box12112_14_gram2_right := by decide +kernel

private def box12112_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram3_run0 : Option (Grid 12) := box12112_14_gram3_run0Rows.map Grid.ofRows
private theorem box12112_14_gram3_run0_eq : (box12112_14_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram3_run0 := by decide +kernel

private theorem box12112_14_gram3_run : box12112_14_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram3_run0 :=
  box12112_14_gram3_run0_eq

private def box12112_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram3_run0 0 0 3 6 (-128483767712916) false).map Grid.toRows)
private def box12112_14_gram3_left : Option (Grid 12) := box12112_14_gram3_leftRows.map Grid.ofRows
private theorem box12112_14_gram3_left_eq : splitChild? row12112Orientation.signs box12112_14_gram3_run0 0 0 3 6 (-128483767712916) false = box12112_14_gram3_left := by decide +kernel

private def box12112_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram3_run0 0 0 3 6 (-128483767712916) true).map Grid.toRows)
private def box12112_14_gram3_right : Option (Grid 12) := box12112_14_gram3_rightRows.map Grid.ofRows
private theorem box12112_14_gram3_right_eq : splitChild? row12112Orientation.signs box12112_14_gram3_run0 0 0 3 6 (-128483767712916) true = box12112_14_gram3_right := by decide +kernel

private def box12112_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram3_left.bind (run row12112Orientation.signs 18 0x956395826582937297629562653263987298928792869376768386738273726386323260))).map Grid.toRows)
private def box12112_14_gram4_run0 : Option (Grid 12) := box12112_14_gram4_run0Rows.map Grid.ofRows
private theorem box12112_14_gram4_run0_eq : (box12112_14_gram3_left.bind (run row12112Orientation.signs 18 0x956395826582937297629562653263987298928792869376768386738273726386323260)) = box12112_14_gram4_run0 := by decide +kernel

private theorem box12112_14_gram4_run : box12112_14_gram3_left.bind (run row12112Orientation.signs 18 0x956395826582937297629562653263987298928792869376768386738273726386323260) = box12112_14_gram4_run0 :=
  box12112_14_gram4_run0_eq

def box12112_14_gram4 : Tree 12 := .close 18 0x956395826582937297629562653263987298928792869376768386738273726386323260
private theorem box12112_14_gram4_checked : box12112_14_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram4_run (by decide +kernel)

private def box12112_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_14_gram5_run0 : Option (Grid 12) := box12112_14_gram5_run0Rows.map Grid.ofRows
private theorem box12112_14_gram5_run0_eq : (box12112_14_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_14_gram5_run0 := by decide +kernel

private theorem box12112_14_gram5_run : box12112_14_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_14_gram5_run0 :=
  box12112_14_gram5_run0_eq

private def box12112_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram5_run0 0 0 2 8 (-159143643527838) false).map Grid.toRows)
private def box12112_14_gram5_left : Option (Grid 12) := box12112_14_gram5_leftRows.map Grid.ofRows
private theorem box12112_14_gram5_left_eq : splitChild? row12112Orientation.signs box12112_14_gram5_run0 0 0 2 8 (-159143643527838) false = box12112_14_gram5_left := by decide +kernel

private def box12112_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram5_run0 0 0 2 8 (-159143643527838) true).map Grid.toRows)
private def box12112_14_gram5_right : Option (Grid 12) := box12112_14_gram5_rightRows.map Grid.ofRows
private theorem box12112_14_gram5_right_eq : splitChild? row12112Orientation.signs box12112_14_gram5_run0 0 0 2 8 (-159143643527838) true = box12112_14_gram5_right := by decide +kernel

private def box12112_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632))).map Grid.toRows)
private def box12112_14_gram6_run0 : Option (Grid 12) := box12112_14_gram6_run0Rows.map Grid.ofRows
private theorem box12112_14_gram6_run0_eq : (box12112_14_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632)) = box12112_14_gram6_run0 := by decide +kernel

private theorem box12112_14_gram6_run : box12112_14_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632) = box12112_14_gram6_run0 :=
  box12112_14_gram6_run0_eq

def box12112_14_gram6 : Tree 12 := .close 16 0x9763937263729762763292712130321072982197729692769285768372838632
private theorem box12112_14_gram6_checked : box12112_14_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram6_run (by decide +kernel)

private theorem box12112_14_gram7_run : box12112_14_gram5_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram5_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram5_right

private def box12112_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram5_right 0 0 2 3 (64522301695346) false).map Grid.toRows)
private def box12112_14_gram7_left : Option (Grid 12) := box12112_14_gram7_leftRows.map Grid.ofRows
private theorem box12112_14_gram7_left_eq : splitChild? row12112Orientation.signs box12112_14_gram5_right 0 0 2 3 (64522301695346) false = box12112_14_gram7_left := by decide +kernel

private def box12112_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram5_right 0 0 2 3 (64522301695346) true).map Grid.toRows)
private def box12112_14_gram7_right : Option (Grid 12) := box12112_14_gram7_rightRows.map Grid.ofRows
private theorem box12112_14_gram7_right_eq : splitChild? row12112Orientation.signs box12112_14_gram5_right 0 0 2 3 (64522301695346) true = box12112_14_gram7_right := by decide +kernel

private def box12112_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram7_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram8_run0 : Option (Grid 12) := box12112_14_gram8_run0Rows.map Grid.ofRows
private theorem box12112_14_gram8_run0_eq : (box12112_14_gram7_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram8_run0 := by decide +kernel

private theorem box12112_14_gram8_run : box12112_14_gram7_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram8_run0 :=
  box12112_14_gram8_run0_eq

private def box12112_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram8_run0 0 0 3 6 (-104552166273386) false).map Grid.toRows)
private def box12112_14_gram8_left : Option (Grid 12) := box12112_14_gram8_leftRows.map Grid.ofRows
private theorem box12112_14_gram8_left_eq : splitChild? row12112Orientation.signs box12112_14_gram8_run0 0 0 3 6 (-104552166273386) false = box12112_14_gram8_left := by decide +kernel

private def box12112_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram8_run0 0 0 3 6 (-104552166273386) true).map Grid.toRows)
private def box12112_14_gram8_right : Option (Grid 12) := box12112_14_gram8_rightRows.map Grid.ofRows
private theorem box12112_14_gram8_right_eq : splitChild? row12112Orientation.signs box12112_14_gram8_run0 0 0 3 6 (-104552166273386) true = box12112_14_gram8_right := by decide +kernel

private def box12112_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_14_gram9_run0 : Option (Grid 12) := box12112_14_gram9_run0Rows.map Grid.ofRows
private theorem box12112_14_gram9_run0_eq : (box12112_14_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_14_gram9_run0 := by decide +kernel

private theorem box12112_14_gram9_run : box12112_14_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_14_gram9_run0 :=
  box12112_14_gram9_run0_eq

private def box12112_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram9_run0 0 0 2 8 (-136498135242242) false).map Grid.toRows)
private def box12112_14_gram9_left : Option (Grid 12) := box12112_14_gram9_leftRows.map Grid.ofRows
private theorem box12112_14_gram9_left_eq : splitChild? row12112Orientation.signs box12112_14_gram9_run0 0 0 2 8 (-136498135242242) false = box12112_14_gram9_left := by decide +kernel

private def box12112_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram9_run0 0 0 2 8 (-136498135242242) true).map Grid.toRows)
private def box12112_14_gram9_right : Option (Grid 12) := box12112_14_gram9_rightRows.map Grid.ofRows
private theorem box12112_14_gram9_right_eq : splitChild? row12112Orientation.signs box12112_14_gram9_run0 0 0 2 8 (-136498135242242) true = box12112_14_gram9_right := by decide +kernel

private def box12112_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram9_left.bind (run row12112Orientation.signs 8 0x97212130729821979276768372838632))).map Grid.toRows)
private def box12112_14_gram10_run0 : Option (Grid 12) := box12112_14_gram10_run0Rows.map Grid.ofRows
private theorem box12112_14_gram10_run0_eq : (box12112_14_gram9_left.bind (run row12112Orientation.signs 8 0x97212130729821979276768372838632)) = box12112_14_gram10_run0 := by decide +kernel

private theorem box12112_14_gram10_run : box12112_14_gram9_left.bind (run row12112Orientation.signs 8 0x97212130729821979276768372838632) = box12112_14_gram10_run0 :=
  box12112_14_gram10_run0_eq

def box12112_14_gram10 : Tree 12 := .close 8 0x97212130729821979276768372838632
private theorem box12112_14_gram10_checked : box12112_14_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram10_run (by decide +kernel)

private def box12112_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram9_right.bind (run row12112Orientation.signs 3 0x639893729286))).map Grid.toRows)
private def box12112_14_gram11_run0 : Option (Grid 12) := box12112_14_gram11_run0Rows.map Grid.ofRows
private theorem box12112_14_gram11_run0_eq : (box12112_14_gram9_right.bind (run row12112Orientation.signs 3 0x639893729286)) = box12112_14_gram11_run0 := by decide +kernel

private theorem box12112_14_gram11_run : box12112_14_gram9_right.bind (run row12112Orientation.signs 3 0x639893729286) = box12112_14_gram11_run0 :=
  box12112_14_gram11_run0_eq

def box12112_14_gram11 : Tree 12 := .close 3 0x639893729286
private theorem box12112_14_gram11_checked : box12112_14_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram11_run (by decide +kernel)

def box12112_14_gram9 : Tree 12 := .split 3 0x867372638632 2 8 (-136498135242242) box12112_14_gram10 box12112_14_gram11
private theorem box12112_14_gram9_checked : box12112_14_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram9_run box12112_14_gram9_left_eq box12112_14_gram9_right_eq box12112_14_gram10_checked box12112_14_gram11_checked

private def box12112_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram8_right.bind (run row12112Orientation.signs 3 0x867372636532))).map Grid.toRows)
private def box12112_14_gram12_run0 : Option (Grid 12) := box12112_14_gram12_run0Rows.map Grid.ofRows
private theorem box12112_14_gram12_run0_eq : (box12112_14_gram8_right.bind (run row12112Orientation.signs 3 0x867372636532)) = box12112_14_gram12_run0 := by decide +kernel

private theorem box12112_14_gram12_run : box12112_14_gram8_right.bind (run row12112Orientation.signs 3 0x867372636532) = box12112_14_gram12_run0 :=
  box12112_14_gram12_run0_eq

private def box12112_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram12_run0 0 0 2 8 (-136498135242242) false).map Grid.toRows)
private def box12112_14_gram12_left : Option (Grid 12) := box12112_14_gram12_leftRows.map Grid.ofRows
private theorem box12112_14_gram12_left_eq : splitChild? row12112Orientation.signs box12112_14_gram12_run0 0 0 2 8 (-136498135242242) false = box12112_14_gram12_left := by decide +kernel

private def box12112_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram12_run0 0 0 2 8 (-136498135242242) true).map Grid.toRows)
private def box12112_14_gram12_right : Option (Grid 12) := box12112_14_gram12_rightRows.map Grid.ofRows
private theorem box12112_14_gram12_right_eq : splitChild? row12112Orientation.signs box12112_14_gram12_run0 0 0 2 8 (-136498135242242) true = box12112_14_gram12_right := by decide +kernel

private def box12112_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram12_left.bind (run row12112Orientation.signs 14 0x63959563958292716398729892769365958292867683728365828632))).map Grid.toRows)
private def box12112_14_gram13_run0 : Option (Grid 12) := box12112_14_gram13_run0Rows.map Grid.ofRows
private theorem box12112_14_gram13_run0_eq : (box12112_14_gram12_left.bind (run row12112Orientation.signs 14 0x63959563958292716398729892769365958292867683728365828632)) = box12112_14_gram13_run0 := by decide +kernel

private theorem box12112_14_gram13_run : box12112_14_gram12_left.bind (run row12112Orientation.signs 14 0x63959563958292716398729892769365958292867683728365828632) = box12112_14_gram13_run0 :=
  box12112_14_gram13_run0_eq

def box12112_14_gram13 : Tree 12 := .close 14 0x63959563958292716398729892769365958292867683728365828632
private theorem box12112_14_gram13_checked : box12112_14_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram13_run (by decide +kernel)

private theorem box12112_14_gram14_run : box12112_14_gram12_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram12_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram12_right

private def box12112_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram12_right 0 0 2 3 (42834451584063) false).map Grid.toRows)
private def box12112_14_gram14_left : Option (Grid 12) := box12112_14_gram14_leftRows.map Grid.ofRows
private theorem box12112_14_gram14_left_eq : splitChild? row12112Orientation.signs box12112_14_gram12_right 0 0 2 3 (42834451584063) false = box12112_14_gram14_left := by decide +kernel

private def box12112_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram12_right 0 0 2 3 (42834451584063) true).map Grid.toRows)
private def box12112_14_gram14_right : Option (Grid 12) := box12112_14_gram14_rightRows.map Grid.ofRows
private theorem box12112_14_gram14_right_eq : splitChild? row12112Orientation.signs box12112_14_gram12_right 0 0 2 3 (42834451584063) true = box12112_14_gram14_right := by decide +kernel

private def box12112_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram14_left.bind (run row12112Orientation.signs 32 0x6398928693658632653263989365958286326532639892869362863263989286936286326398928693628632639893628632639893628632639893628632639893628632639893628632639893629271728386322130))).map Grid.toRows)
private def box12112_14_gram15_run0 : Option (Grid 12) := box12112_14_gram15_run0Rows.map Grid.ofRows
private theorem box12112_14_gram15_run0_eq : (box12112_14_gram14_left.bind (run row12112Orientation.signs 32 0x6398928693658632653263989365958286326532639892869362863263989286936286326398928693628632639893628632639893628632639893628632639893628632639893628632639893629271728386322130)) = box12112_14_gram15_run0 := by decide +kernel

private def box12112_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram15_run0.bind (run row12112Orientation.signs 11 0x63989286936586326532639893659582863265326398))).map Grid.toRows)
private def box12112_14_gram15_run32 : Option (Grid 12) := box12112_14_gram15_run32Rows.map Grid.ofRows
private theorem box12112_14_gram15_run32_eq : (box12112_14_gram15_run0.bind (run row12112Orientation.signs 11 0x63989286936586326532639893659582863265326398)) = box12112_14_gram15_run32 := by decide +kernel

private theorem box12112_14_gram15_run : box12112_14_gram14_left.bind (run row12112Orientation.signs 43 0x6398928693658632653263989365958286326532639892869362863263989286936286326398928693628632639893628632639893628632639893628632639893628632639893628632639893629271728386322130) = box12112_14_gram15_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6398928693658632653263989365958286326532639892869362863263989286936286326398928693628632639893628632639893628632639893628632639893628632639893628632639893629271728386322130 box12112_14_gram15_run0_eq (box12112_14_gram15_run32_eq)

private def box12112_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram15_run32 0 0 2 8 (-125175381099444) false).map Grid.toRows)
private def box12112_14_gram15_left : Option (Grid 12) := box12112_14_gram15_leftRows.map Grid.ofRows
private theorem box12112_14_gram15_left_eq : splitChild? row12112Orientation.signs box12112_14_gram15_run32 0 0 2 8 (-125175381099444) false = box12112_14_gram15_left := by decide +kernel

private def box12112_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram15_run32 0 0 2 8 (-125175381099444) true).map Grid.toRows)
private def box12112_14_gram15_right : Option (Grid 12) := box12112_14_gram15_rightRows.map Grid.ofRows
private theorem box12112_14_gram15_right_eq : splitChild? row12112Orientation.signs box12112_14_gram15_run32 0 0 2 8 (-125175381099444) true = box12112_14_gram15_right := by decide +kernel

private def box12112_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram15_left.bind (run row12112Orientation.signs 3 0x928595636582))).map Grid.toRows)
private def box12112_14_gram16_run0 : Option (Grid 12) := box12112_14_gram16_run0Rows.map Grid.ofRows
private theorem box12112_14_gram16_run0_eq : (box12112_14_gram15_left.bind (run row12112Orientation.signs 3 0x928595636582)) = box12112_14_gram16_run0 := by decide +kernel

private theorem box12112_14_gram16_run : box12112_14_gram15_left.bind (run row12112Orientation.signs 3 0x928595636582) = box12112_14_gram16_run0 :=
  box12112_14_gram16_run0_eq

def box12112_14_gram16 : Tree 12 := .close 3 0x928595636582
private theorem box12112_14_gram16_checked : box12112_14_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram16_run (by decide +kernel)

private def box12112_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram15_right.bind (run row12112Orientation.signs 6 0x928595639582658253828632))).map Grid.toRows)
private def box12112_14_gram17_run0 : Option (Grid 12) := box12112_14_gram17_run0Rows.map Grid.ofRows
private theorem box12112_14_gram17_run0_eq : (box12112_14_gram15_right.bind (run row12112Orientation.signs 6 0x928595639582658253828632)) = box12112_14_gram17_run0 := by decide +kernel

private theorem box12112_14_gram17_run : box12112_14_gram15_right.bind (run row12112Orientation.signs 6 0x928595639582658253828632) = box12112_14_gram17_run0 :=
  box12112_14_gram17_run0_eq

def box12112_14_gram17 : Tree 12 := .close 6 0x928595639582658253828632
private theorem box12112_14_gram17_checked : box12112_14_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram17_run (by decide +kernel)

def box12112_14_gram15 : Tree 12 := .split 43 0x6398928693658632653263989365958286326532639892869362863263989286936286326398928693628632639893628632639893628632639893628632639893628632639893628632639893629271728386322130 2 8 (-125175381099444) box12112_14_gram16 box12112_14_gram17
private theorem box12112_14_gram15_checked : box12112_14_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram15_run box12112_14_gram15_left_eq box12112_14_gram15_right_eq box12112_14_gram16_checked box12112_14_gram17_checked

private def box12112_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram14_right.bind (run row12112Orientation.signs 10 0x9762763292717296928676837283863292712130))).map Grid.toRows)
private def box12112_14_gram18_run0 : Option (Grid 12) := box12112_14_gram18_run0Rows.map Grid.ofRows
private theorem box12112_14_gram18_run0_eq : (box12112_14_gram14_right.bind (run row12112Orientation.signs 10 0x9762763292717296928676837283863292712130)) = box12112_14_gram18_run0 := by decide +kernel

private theorem box12112_14_gram18_run : box12112_14_gram14_right.bind (run row12112Orientation.signs 10 0x9762763292717296928676837283863292712130) = box12112_14_gram18_run0 :=
  box12112_14_gram18_run0_eq

def box12112_14_gram18 : Tree 12 := .close 10 0x9762763292717296928676837283863292712130
private theorem box12112_14_gram18_checked : box12112_14_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram18_run (by decide +kernel)

def box12112_14_gram14 : Tree 12 := .split 0 0x0 2 3 (42834451584063) box12112_14_gram15 box12112_14_gram18
private theorem box12112_14_gram14_checked : box12112_14_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram14_run box12112_14_gram14_left_eq box12112_14_gram14_right_eq box12112_14_gram15_checked box12112_14_gram18_checked

def box12112_14_gram12 : Tree 12 := .split 3 0x867372636532 2 8 (-136498135242242) box12112_14_gram13 box12112_14_gram14
private theorem box12112_14_gram12_checked : box12112_14_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram12_run box12112_14_gram12_left_eq box12112_14_gram12_right_eq box12112_14_gram13_checked box12112_14_gram14_checked

def box12112_14_gram8 : Tree 12 := .split 1 0x7283 3 6 (-104552166273386) box12112_14_gram9 box12112_14_gram12
private theorem box12112_14_gram8_checked : box12112_14_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram8_run box12112_14_gram8_left_eq box12112_14_gram8_right_eq box12112_14_gram9_checked box12112_14_gram12_checked

private def box12112_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram7_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320))).map Grid.toRows)
private def box12112_14_gram19_run0 : Option (Grid 12) := box12112_14_gram19_run0Rows.map Grid.ofRows
private theorem box12112_14_gram19_run0_eq : (box12112_14_gram7_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320)) = box12112_14_gram19_run0 := by decide +kernel

private theorem box12112_14_gram19_run : box12112_14_gram7_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320) = box12112_14_gram19_run0 :=
  box12112_14_gram19_run0_eq

def box12112_14_gram19 : Tree 12 := .close 11 0x92769285768372837263956286326532927121306320
private theorem box12112_14_gram19_checked : box12112_14_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram19_run (by decide +kernel)

def box12112_14_gram7 : Tree 12 := .split 0 0x0 2 3 (64522301695346) box12112_14_gram8 box12112_14_gram19
private theorem box12112_14_gram7_checked : box12112_14_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram7_run box12112_14_gram7_left_eq box12112_14_gram7_right_eq box12112_14_gram8_checked box12112_14_gram19_checked

def box12112_14_gram5 : Tree 12 := .split 1 0x7263 2 8 (-159143643527838) box12112_14_gram6 box12112_14_gram7
private theorem box12112_14_gram5_checked : box12112_14_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram5_run box12112_14_gram5_left_eq box12112_14_gram5_right_eq box12112_14_gram6_checked box12112_14_gram7_checked

def box12112_14_gram3 : Tree 12 := .split 1 0x7283 3 6 (-128483767712916) box12112_14_gram4 box12112_14_gram5
private theorem box12112_14_gram3_checked : box12112_14_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram3_run box12112_14_gram3_left_eq box12112_14_gram3_right_eq box12112_14_gram4_checked box12112_14_gram5_checked

private theorem box12112_14_gram20_run : box12112_14_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram2_right

private def box12112_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram2_right 0 0 3 6 (-128483767712916) false).map Grid.toRows)
private def box12112_14_gram20_left : Option (Grid 12) := box12112_14_gram20_leftRows.map Grid.ofRows
private theorem box12112_14_gram20_left_eq : splitChild? row12112Orientation.signs box12112_14_gram2_right 0 0 3 6 (-128483767712916) false = box12112_14_gram20_left := by decide +kernel

private def box12112_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram2_right 0 0 3 6 (-128483767712916) true).map Grid.toRows)
private def box12112_14_gram20_right : Option (Grid 12) := box12112_14_gram20_rightRows.map Grid.ofRows
private theorem box12112_14_gram20_right_eq : splitChild? row12112Orientation.signs box12112_14_gram2_right 0 0 3 6 (-128483767712916) true = box12112_14_gram20_right := by decide +kernel

private def box12112_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram20_left.bind (run row12112Orientation.signs 28 0x807381633260613063988673706360323260639886736398867393626032326086306398936260323260863092b686736173b26360323260))).map Grid.toRows)
private def box12112_14_gram21_run0 : Option (Grid 12) := box12112_14_gram21_run0Rows.map Grid.ofRows
private theorem box12112_14_gram21_run0_eq : (box12112_14_gram20_left.bind (run row12112Orientation.signs 28 0x807381633260613063988673706360323260639886736398867393626032326086306398936260323260863092b686736173b26360323260)) = box12112_14_gram21_run0 := by decide +kernel

private theorem box12112_14_gram21_run : box12112_14_gram20_left.bind (run row12112Orientation.signs 28 0x807381633260613063988673706360323260639886736398867393626032326086306398936260323260863092b686736173b26360323260) = box12112_14_gram21_run0 :=
  box12112_14_gram21_run0_eq

private def box12112_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram21_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram21_left : Option (Grid 12) := box12112_14_gram21_leftRows.map Grid.ofRows
private theorem box12112_14_gram21_left_eq : splitChild? row12112Orientation.signs box12112_14_gram21_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram21_left := by decide +kernel

private def box12112_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram21_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram21_right : Option (Grid 12) := box12112_14_gram21_rightRows.map Grid.ofRows
private theorem box12112_14_gram21_right_eq : splitChild? row12112Orientation.signs box12112_14_gram21_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram21_right := by decide +kernel

private def box12112_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram21_left.bind (run row12112Orientation.signs 4 0x6398867363988632))).map Grid.toRows)
private def box12112_14_gram22_run0 : Option (Grid 12) := box12112_14_gram22_run0Rows.map Grid.ofRows
private theorem box12112_14_gram22_run0_eq : (box12112_14_gram21_left.bind (run row12112Orientation.signs 4 0x6398867363988632)) = box12112_14_gram22_run0 := by decide +kernel

private theorem box12112_14_gram22_run : box12112_14_gram21_left.bind (run row12112Orientation.signs 4 0x6398867363988632) = box12112_14_gram22_run0 :=
  box12112_14_gram22_run0_eq

def box12112_14_gram22 : Tree 12 := .close 4 0x6398867363988632
private theorem box12112_14_gram22_checked : box12112_14_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram22_run (by decide +kernel)

private def box12112_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram21_right.bind (run row12112Orientation.signs 18 0x104343824082843242818431432143104210403121808132438121804285813221808130))).map Grid.toRows)
private def box12112_14_gram23_run0 : Option (Grid 12) := box12112_14_gram23_run0Rows.map Grid.ofRows
private theorem box12112_14_gram23_run0_eq : (box12112_14_gram21_right.bind (run row12112Orientation.signs 18 0x104343824082843242818431432143104210403121808132438121804285813221808130)) = box12112_14_gram23_run0 := by decide +kernel

private theorem box12112_14_gram23_run : box12112_14_gram21_right.bind (run row12112Orientation.signs 18 0x104343824082843242818431432143104210403121808132438121804285813221808130) = box12112_14_gram23_run0 :=
  box12112_14_gram23_run0_eq

def box12112_14_gram23 : Tree 12 := .close 18 0x104343824082843242818431432143104210403121808132438121804285813221808130
private theorem box12112_14_gram23_checked : box12112_14_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram23_run (by decide +kernel)

def box12112_14_gram21 : Tree 12 := .split 28 0x807381633260613063988673706360323260639886736398867393626032326086306398936260323260863092b686736173b26360323260 2 8 (-67499614214713) box12112_14_gram22 box12112_14_gram23
private theorem box12112_14_gram21_checked : box12112_14_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram21_run box12112_14_gram21_left_eq box12112_14_gram21_right_eq box12112_14_gram22_checked box12112_14_gram23_checked

private def box12112_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram20_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_14_gram24_run0 : Option (Grid 12) := box12112_14_gram24_run0Rows.map Grid.ofRows
private theorem box12112_14_gram24_run0_eq : (box12112_14_gram20_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_14_gram24_run0 := by decide +kernel

private theorem box12112_14_gram24_run : box12112_14_gram20_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_14_gram24_run0 :=
  box12112_14_gram24_run0_eq

private def box12112_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram24_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram24_left : Option (Grid 12) := box12112_14_gram24_leftRows.map Grid.ofRows
private theorem box12112_14_gram24_left_eq : splitChild? row12112Orientation.signs box12112_14_gram24_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram24_left := by decide +kernel

private def box12112_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram24_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram24_right : Option (Grid 12) := box12112_14_gram24_rightRows.map Grid.ofRows
private theorem box12112_14_gram24_right_eq : splitChild? row12112Orientation.signs box12112_14_gram24_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram24_right := by decide +kernel

private theorem box12112_14_gram25_run : box12112_14_gram24_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram24_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram24_left

private def box12112_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram24_left 0 0 2 3 (64522301695346) false).map Grid.toRows)
private def box12112_14_gram25_left : Option (Grid 12) := box12112_14_gram25_leftRows.map Grid.ofRows
private theorem box12112_14_gram25_left_eq : splitChild? row12112Orientation.signs box12112_14_gram24_left 0 0 2 3 (64522301695346) false = box12112_14_gram25_left := by decide +kernel

private def box12112_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram24_left 0 0 2 3 (64522301695346) true).map Grid.toRows)
private def box12112_14_gram25_right : Option (Grid 12) := box12112_14_gram25_rightRows.map Grid.ofRows
private theorem box12112_14_gram25_right_eq : splitChild? row12112Orientation.signs box12112_14_gram24_left 0 0 2 3 (64522301695346) true = box12112_14_gram25_right := by decide +kernel

private def box12112_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram25_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_14_gram26_run0 : Option (Grid 12) := box12112_14_gram26_run0Rows.map Grid.ofRows
private theorem box12112_14_gram26_run0_eq : (box12112_14_gram25_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_14_gram26_run0 := by decide +kernel

private theorem box12112_14_gram26_run : box12112_14_gram25_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_14_gram26_run0 :=
  box12112_14_gram26_run0_eq

private def box12112_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram26_run0 0 0 3 6 (-104552166273386) false).map Grid.toRows)
private def box12112_14_gram26_left : Option (Grid 12) := box12112_14_gram26_leftRows.map Grid.ofRows
private theorem box12112_14_gram26_left_eq : splitChild? row12112Orientation.signs box12112_14_gram26_run0 0 0 3 6 (-104552166273386) false = box12112_14_gram26_left := by decide +kernel

private def box12112_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram26_run0 0 0 3 6 (-104552166273386) true).map Grid.toRows)
private def box12112_14_gram26_right : Option (Grid 12) := box12112_14_gram26_rightRows.map Grid.ofRows
private theorem box12112_14_gram26_right_eq : splitChild? row12112Orientation.signs box12112_14_gram26_run0 0 0 3 6 (-104552166273386) true = box12112_14_gram26_right := by decide +kernel

private def box12112_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram26_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_14_gram27_run0 : Option (Grid 12) := box12112_14_gram27_run0Rows.map Grid.ofRows
private theorem box12112_14_gram27_run0_eq : (box12112_14_gram26_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_14_gram27_run0 := by decide +kernel

private theorem box12112_14_gram27_run : box12112_14_gram26_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_14_gram27_run0 :=
  box12112_14_gram27_run0_eq

private def box12112_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram27_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram27_left : Option (Grid 12) := box12112_14_gram27_leftRows.map Grid.ofRows
private theorem box12112_14_gram27_left_eq : splitChild? row12112Orientation.signs box12112_14_gram27_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram27_left := by decide +kernel

private def box12112_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram27_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram27_right : Option (Grid 12) := box12112_14_gram27_rightRows.map Grid.ofRows
private theorem box12112_14_gram27_right_eq : splitChild? row12112Orientation.signs box12112_14_gram27_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram27_right := by decide +kernel

private def box12112_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram27_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram28_run0 : Option (Grid 12) := box12112_14_gram28_run0Rows.map Grid.ofRows
private theorem box12112_14_gram28_run0_eq : (box12112_14_gram27_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram28_run0 := by decide +kernel

private theorem box12112_14_gram28_run : box12112_14_gram27_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram28_run0 :=
  box12112_14_gram28_run0_eq

private def box12112_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram28_run0 0 0 2 3 (42834451584063) false).map Grid.toRows)
private def box12112_14_gram28_left : Option (Grid 12) := box12112_14_gram28_leftRows.map Grid.ofRows
private theorem box12112_14_gram28_left_eq : splitChild? row12112Orientation.signs box12112_14_gram28_run0 0 0 2 3 (42834451584063) false = box12112_14_gram28_left := by decide +kernel

private def box12112_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram28_run0 0 0 2 3 (42834451584063) true).map Grid.toRows)
private def box12112_14_gram28_right : Option (Grid 12) := box12112_14_gram28_rightRows.map Grid.ofRows
private theorem box12112_14_gram28_right_eq : splitChild? row12112Orientation.signs box12112_14_gram28_run0 0 0 2 3 (42834451584063) true = box12112_14_gram28_right := by decide +kernel

private def box12112_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram28_left.bind (run row12112Orientation.signs 11 0x92869285956386326532639893629287928672838632))).map Grid.toRows)
private def box12112_14_gram29_run0 : Option (Grid 12) := box12112_14_gram29_run0Rows.map Grid.ofRows
private theorem box12112_14_gram29_run0_eq : (box12112_14_gram28_left.bind (run row12112Orientation.signs 11 0x92869285956386326532639893629287928672838632)) = box12112_14_gram29_run0 := by decide +kernel

private theorem box12112_14_gram29_run : box12112_14_gram28_left.bind (run row12112Orientation.signs 11 0x92869285956386326532639893629287928672838632) = box12112_14_gram29_run0 :=
  box12112_14_gram29_run0_eq

def box12112_14_gram29 : Tree 12 := .close 11 0x92869285956386326532639893629287928672838632
private theorem box12112_14_gram29_checked : box12112_14_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram29_run (by decide +kernel)

private def box12112_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram28_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130))).map Grid.toRows)
private def box12112_14_gram30_run0 : Option (Grid 12) := box12112_14_gram30_run0Rows.map Grid.ofRows
private theorem box12112_14_gram30_run0_eq : (box12112_14_gram28_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130)) = box12112_14_gram30_run0 := by decide +kernel

private theorem box12112_14_gram30_run : box12112_14_gram28_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130) = box12112_14_gram30_run0 :=
  box12112_14_gram30_run0_eq

def box12112_14_gram30 : Tree 12 := .close 8 0x20877296928676837283863292712130
private theorem box12112_14_gram30_checked : box12112_14_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram30_run (by decide +kernel)

def box12112_14_gram28 : Tree 12 := .split 1 0x7283 2 3 (42834451584063) box12112_14_gram29 box12112_14_gram30
private theorem box12112_14_gram28_checked : box12112_14_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram28_run box12112_14_gram28_left_eq box12112_14_gram28_right_eq box12112_14_gram29_checked box12112_14_gram30_checked

private theorem box12112_14_gram31_run : box12112_14_gram27_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram27_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram27_right

private def box12112_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram27_right 0 0 2 3 (42834451584063) false).map Grid.toRows)
private def box12112_14_gram31_left : Option (Grid 12) := box12112_14_gram31_leftRows.map Grid.ofRows
private theorem box12112_14_gram31_left_eq : splitChild? row12112Orientation.signs box12112_14_gram27_right 0 0 2 3 (42834451584063) false = box12112_14_gram31_left := by decide +kernel

private def box12112_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram27_right 0 0 2 3 (42834451584063) true).map Grid.toRows)
private def box12112_14_gram31_right : Option (Grid 12) := box12112_14_gram31_rightRows.map Grid.ofRows
private theorem box12112_14_gram31_right_eq : splitChild? row12112Orientation.signs box12112_14_gram27_right 0 0 2 3 (42834451584063) true = box12112_14_gram31_right := by decide +kernel

private def box12112_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram31_left.bind (run row12112Orientation.signs 9 0x829692636398928393629287928672838632))).map Grid.toRows)
private def box12112_14_gram32_run0 : Option (Grid 12) := box12112_14_gram32_run0Rows.map Grid.ofRows
private theorem box12112_14_gram32_run0_eq : (box12112_14_gram31_left.bind (run row12112Orientation.signs 9 0x829692636398928393629287928672838632)) = box12112_14_gram32_run0 := by decide +kernel

private theorem box12112_14_gram32_run : box12112_14_gram31_left.bind (run row12112Orientation.signs 9 0x829692636398928393629287928672838632) = box12112_14_gram32_run0 :=
  box12112_14_gram32_run0_eq

def box12112_14_gram32 : Tree 12 := .close 9 0x829692636398928393629287928672838632
private theorem box12112_14_gram32_checked : box12112_14_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram32_run (by decide +kernel)

private def box12112_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram31_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130))).map Grid.toRows)
private def box12112_14_gram33_run0 : Option (Grid 12) := box12112_14_gram33_run0Rows.map Grid.ofRows
private theorem box12112_14_gram33_run0_eq : (box12112_14_gram31_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130)) = box12112_14_gram33_run0 := by decide +kernel

private theorem box12112_14_gram33_run : box12112_14_gram31_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130) = box12112_14_gram33_run0 :=
  box12112_14_gram33_run0_eq

def box12112_14_gram33 : Tree 12 := .close 8 0x82969283936292719286728386322130
private theorem box12112_14_gram33_checked : box12112_14_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram33_run (by decide +kernel)

def box12112_14_gram31 : Tree 12 := .split 0 0x0 2 3 (42834451584063) box12112_14_gram32 box12112_14_gram33
private theorem box12112_14_gram31_checked : box12112_14_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram31_run box12112_14_gram31_left_eq box12112_14_gram31_right_eq box12112_14_gram32_checked box12112_14_gram33_checked

def box12112_14_gram27 : Tree 12 := .split 1 0x8673 2 8 (-90676120585679) box12112_14_gram28 box12112_14_gram31
private theorem box12112_14_gram27_checked : box12112_14_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram27_run box12112_14_gram27_left_eq box12112_14_gram27_right_eq box12112_14_gram28_checked box12112_14_gram31_checked

private def box12112_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram26_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_14_gram34_run0 : Option (Grid 12) := box12112_14_gram34_run0Rows.map Grid.ofRows
private theorem box12112_14_gram34_run0_eq : (box12112_14_gram26_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_14_gram34_run0 := by decide +kernel

private theorem box12112_14_gram34_run : box12112_14_gram26_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_14_gram34_run0 :=
  box12112_14_gram34_run0_eq

private def box12112_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram34_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram34_left : Option (Grid 12) := box12112_14_gram34_leftRows.map Grid.ofRows
private theorem box12112_14_gram34_left_eq : splitChild? row12112Orientation.signs box12112_14_gram34_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram34_left := by decide +kernel

private def box12112_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram34_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram34_right : Option (Grid 12) := box12112_14_gram34_rightRows.map Grid.ofRows
private theorem box12112_14_gram34_right_eq : splitChild? row12112Orientation.signs box12112_14_gram34_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram34_right := by decide +kernel

private theorem box12112_14_gram35_run : box12112_14_gram34_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram34_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram34_left

private def box12112_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram34_left 0 0 2 3 (42834451584063) false).map Grid.toRows)
private def box12112_14_gram35_left : Option (Grid 12) := box12112_14_gram35_leftRows.map Grid.ofRows
private theorem box12112_14_gram35_left_eq : splitChild? row12112Orientation.signs box12112_14_gram34_left 0 0 2 3 (42834451584063) false = box12112_14_gram35_left := by decide +kernel

private def box12112_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram34_left 0 0 2 3 (42834451584063) true).map Grid.toRows)
private def box12112_14_gram35_right : Option (Grid 12) := box12112_14_gram35_rightRows.map Grid.ofRows
private theorem box12112_14_gram35_right_eq : splitChild? row12112Orientation.signs box12112_14_gram34_left 0 0 2 3 (42834451584063) true = box12112_14_gram35_right := by decide +kernel

private def box12112_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram35_left.bind (run row12112Orientation.signs 2 0x92877283))).map Grid.toRows)
private def box12112_14_gram36_run0 : Option (Grid 12) := box12112_14_gram36_run0Rows.map Grid.ofRows
private theorem box12112_14_gram36_run0_eq : (box12112_14_gram35_left.bind (run row12112Orientation.signs 2 0x92877283)) = box12112_14_gram36_run0 := by decide +kernel

private theorem box12112_14_gram36_run : box12112_14_gram35_left.bind (run row12112Orientation.signs 2 0x92877283) = box12112_14_gram36_run0 :=
  box12112_14_gram36_run0_eq

private def box12112_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram36_run0 0 0 3 6 (-92586365553621) false).map Grid.toRows)
private def box12112_14_gram36_left : Option (Grid 12) := box12112_14_gram36_leftRows.map Grid.ofRows
private theorem box12112_14_gram36_left_eq : splitChild? row12112Orientation.signs box12112_14_gram36_run0 0 0 3 6 (-92586365553621) false = box12112_14_gram36_left := by decide +kernel

private def box12112_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram36_run0 0 0 3 6 (-92586365553621) true).map Grid.toRows)
private def box12112_14_gram36_right : Option (Grid 12) := box12112_14_gram36_rightRows.map Grid.ofRows
private theorem box12112_14_gram36_right_eq : splitChild? row12112Orientation.signs box12112_14_gram36_run0 0 0 3 6 (-92586365553621) true = box12112_14_gram36_right := by decide +kernel

private def box12112_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram36_left.bind (run row12112Orientation.signs 7 0x8296928595636532639893628632))).map Grid.toRows)
private def box12112_14_gram37_run0 : Option (Grid 12) := box12112_14_gram37_run0Rows.map Grid.ofRows
private theorem box12112_14_gram37_run0_eq : (box12112_14_gram36_left.bind (run row12112Orientation.signs 7 0x8296928595636532639893628632)) = box12112_14_gram37_run0 := by decide +kernel

private theorem box12112_14_gram37_run : box12112_14_gram36_left.bind (run row12112Orientation.signs 7 0x8296928595636532639893628632) = box12112_14_gram37_run0 :=
  box12112_14_gram37_run0_eq

def box12112_14_gram37 : Tree 12 := .close 7 0x8296928595636532639893628632
private theorem box12112_14_gram37_checked : box12112_14_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram37_run (by decide +kernel)

private theorem box12112_14_gram38_run : box12112_14_gram36_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram36_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram36_right

private def box12112_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram36_right 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram38_left : Option (Grid 12) := box12112_14_gram38_leftRows.map Grid.ofRows
private theorem box12112_14_gram38_left_eq : splitChild? row12112Orientation.signs box12112_14_gram36_right 0 0 2 8 (-102264373771162) false = box12112_14_gram38_left := by decide +kernel

private def box12112_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram36_right 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram38_right : Option (Grid 12) := box12112_14_gram38_rightRows.map Grid.ofRows
private theorem box12112_14_gram38_right_eq : splitChild? row12112Orientation.signs box12112_14_gram36_right 0 0 2 8 (-102264373771162) true = box12112_14_gram38_right := by decide +kernel

private def box12112_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram38_left.bind (run row12112Orientation.signs 8 0x92869276928576837283956365828632))).map Grid.toRows)
private def box12112_14_gram39_run0 : Option (Grid 12) := box12112_14_gram39_run0Rows.map Grid.ofRows
private theorem box12112_14_gram39_run0_eq : (box12112_14_gram38_left.bind (run row12112Orientation.signs 8 0x92869276928576837283956365828632)) = box12112_14_gram39_run0 := by decide +kernel

private theorem box12112_14_gram39_run : box12112_14_gram38_left.bind (run row12112Orientation.signs 8 0x92869276928576837283956365828632) = box12112_14_gram39_run0 :=
  box12112_14_gram39_run0_eq

def box12112_14_gram39 : Tree 12 := .close 8 0x92869276928576837283956365828632
private theorem box12112_14_gram39_checked : box12112_14_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram39_run (by decide +kernel)

private def box12112_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram38_right.bind (run row12112Orientation.signs 7 0x8296927692857683956365828632))).map Grid.toRows)
private def box12112_14_gram40_run0 : Option (Grid 12) := box12112_14_gram40_run0Rows.map Grid.ofRows
private theorem box12112_14_gram40_run0_eq : (box12112_14_gram38_right.bind (run row12112Orientation.signs 7 0x8296927692857683956365828632)) = box12112_14_gram40_run0 := by decide +kernel

private theorem box12112_14_gram40_run : box12112_14_gram38_right.bind (run row12112Orientation.signs 7 0x8296927692857683956365828632) = box12112_14_gram40_run0 :=
  box12112_14_gram40_run0_eq

def box12112_14_gram40 : Tree 12 := .close 7 0x8296927692857683956365828632
private theorem box12112_14_gram40_checked : box12112_14_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram40_run (by decide +kernel)

def box12112_14_gram38 : Tree 12 := .split 0 0x0 2 8 (-102264373771162) box12112_14_gram39 box12112_14_gram40
private theorem box12112_14_gram38_checked : box12112_14_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram38_run box12112_14_gram38_left_eq box12112_14_gram38_right_eq box12112_14_gram39_checked box12112_14_gram40_checked

def box12112_14_gram36 : Tree 12 := .split 2 0x92877283 3 6 (-92586365553621) box12112_14_gram37 box12112_14_gram38
private theorem box12112_14_gram36_checked : box12112_14_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram36_run box12112_14_gram36_left_eq box12112_14_gram36_right_eq box12112_14_gram37_checked box12112_14_gram38_checked

private def box12112_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram35_right.bind (run row12112Orientation.signs 7 0x9562928393626532927172832130))).map Grid.toRows)
private def box12112_14_gram41_run0 : Option (Grid 12) := box12112_14_gram41_run0Rows.map Grid.ofRows
private theorem box12112_14_gram41_run0_eq : (box12112_14_gram35_right.bind (run row12112Orientation.signs 7 0x9562928393626532927172832130)) = box12112_14_gram41_run0 := by decide +kernel

private theorem box12112_14_gram41_run : box12112_14_gram35_right.bind (run row12112Orientation.signs 7 0x9562928393626532927172832130) = box12112_14_gram41_run0 :=
  box12112_14_gram41_run0_eq

private def box12112_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram41_run0 0 0 3 6 (-92586365553621) false).map Grid.toRows)
private def box12112_14_gram41_left : Option (Grid 12) := box12112_14_gram41_leftRows.map Grid.ofRows
private theorem box12112_14_gram41_left_eq : splitChild? row12112Orientation.signs box12112_14_gram41_run0 0 0 3 6 (-92586365553621) false = box12112_14_gram41_left := by decide +kernel

private def box12112_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram41_run0 0 0 3 6 (-92586365553621) true).map Grid.toRows)
private def box12112_14_gram41_right : Option (Grid 12) := box12112_14_gram41_rightRows.map Grid.ofRows
private theorem box12112_14_gram41_right_eq : splitChild? row12112Orientation.signs box12112_14_gram41_run0 0 0 3 6 (-92586365553621) true = box12112_14_gram41_right := by decide +kernel

private def box12112_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram41_left.bind (run row12112Orientation.signs 8 0x92869276928576839563956286326532))).map Grid.toRows)
private def box12112_14_gram42_run0 : Option (Grid 12) := box12112_14_gram42_run0Rows.map Grid.ofRows
private theorem box12112_14_gram42_run0_eq : (box12112_14_gram41_left.bind (run row12112Orientation.signs 8 0x92869276928576839563956286326532)) = box12112_14_gram42_run0 := by decide +kernel

private theorem box12112_14_gram42_run : box12112_14_gram41_left.bind (run row12112Orientation.signs 8 0x92869276928576839563956286326532) = box12112_14_gram42_run0 :=
  box12112_14_gram42_run0_eq

def box12112_14_gram42 : Tree 12 := .close 8 0x92869276928576839563956286326532
private theorem box12112_14_gram42_checked : box12112_14_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram42_run (by decide +kernel)

private def box12112_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram41_right.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_14_gram43_run0 : Option (Grid 12) := box12112_14_gram43_run0Rows.map Grid.ofRows
private theorem box12112_14_gram43_run0_eq : (box12112_14_gram41_right.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_14_gram43_run0 := by decide +kernel

private theorem box12112_14_gram43_run : box12112_14_gram41_right.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_14_gram43_run0 :=
  box12112_14_gram43_run0_eq

def box12112_14_gram43 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_14_gram43_checked : box12112_14_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram43_run (by decide +kernel)

def box12112_14_gram41 : Tree 12 := .split 7 0x9562928393626532927172832130 3 6 (-92586365553621) box12112_14_gram42 box12112_14_gram43
private theorem box12112_14_gram41_checked : box12112_14_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram41_run box12112_14_gram41_left_eq box12112_14_gram41_right_eq box12112_14_gram42_checked box12112_14_gram43_checked

def box12112_14_gram35 : Tree 12 := .split 0 0x0 2 3 (42834451584063) box12112_14_gram36 box12112_14_gram41
private theorem box12112_14_gram35_checked : box12112_14_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram35_run box12112_14_gram35_left_eq box12112_14_gram35_right_eq box12112_14_gram36_checked box12112_14_gram41_checked

private def box12112_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram34_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_14_gram44_run0 : Option (Grid 12) := box12112_14_gram44_run0Rows.map Grid.ofRows
private theorem box12112_14_gram44_run0_eq : (box12112_14_gram34_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_14_gram44_run0 := by decide +kernel

private theorem box12112_14_gram44_run : box12112_14_gram34_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_14_gram44_run0 :=
  box12112_14_gram44_run0_eq

private def box12112_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram44_run0 0 0 2 3 (42834451584063) false).map Grid.toRows)
private def box12112_14_gram44_left : Option (Grid 12) := box12112_14_gram44_leftRows.map Grid.ofRows
private theorem box12112_14_gram44_left_eq : splitChild? row12112Orientation.signs box12112_14_gram44_run0 0 0 2 3 (42834451584063) false = box12112_14_gram44_left := by decide +kernel

private def box12112_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram44_run0 0 0 2 3 (42834451584063) true).map Grid.toRows)
private def box12112_14_gram44_right : Option (Grid 12) := box12112_14_gram44_rightRows.map Grid.ofRows
private theorem box12112_14_gram44_right_eq : splitChild? row12112Orientation.signs box12112_14_gram44_run0 0 0 2 3 (42834451584063) true = box12112_14_gram44_right := by decide +kernel

private def box12112_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram44_left.bind (run row12112Orientation.signs 27 0x816464838432613243814281843142314310421081324031438121808132218081638153513251638632512050628652653261322130))).map Grid.toRows)
private def box12112_14_gram45_run0 : Option (Grid 12) := box12112_14_gram45_run0Rows.map Grid.ofRows
private theorem box12112_14_gram45_run0_eq : (box12112_14_gram44_left.bind (run row12112Orientation.signs 27 0x816464838432613243814281843142314310421081324031438121808132218081638153513251638632512050628652653261322130)) = box12112_14_gram45_run0 := by decide +kernel

private theorem box12112_14_gram45_run : box12112_14_gram44_left.bind (run row12112Orientation.signs 27 0x816464838432613243814281843142314310421081324031438121808132218081638153513251638632512050628652653261322130) = box12112_14_gram45_run0 :=
  box12112_14_gram45_run0_eq

def box12112_14_gram45 : Tree 12 := .close 27 0x816464838432613243814281843142314310421081324031438121808132218081638153513251638632512050628652653261322130
private theorem box12112_14_gram45_checked : box12112_14_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram45_run (by decide +kernel)

private def box12112_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram44_right.bind (run row12112Orientation.signs 20 0x21844263648243826452843242818431432143104210403143104031865265324381538281322130))).map Grid.toRows)
private def box12112_14_gram46_run0 : Option (Grid 12) := box12112_14_gram46_run0Rows.map Grid.ofRows
private theorem box12112_14_gram46_run0_eq : (box12112_14_gram44_right.bind (run row12112Orientation.signs 20 0x21844263648243826452843242818431432143104210403143104031865265324381538281322130)) = box12112_14_gram46_run0 := by decide +kernel

private theorem box12112_14_gram46_run : box12112_14_gram44_right.bind (run row12112Orientation.signs 20 0x21844263648243826452843242818431432143104210403143104031865265324381538281322130) = box12112_14_gram46_run0 :=
  box12112_14_gram46_run0_eq

def box12112_14_gram46 : Tree 12 := .close 20 0x21844263648243826452843242818431432143104210403143104031865265324381538281322130
private theorem box12112_14_gram46_checked : box12112_14_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram46_run (by decide +kernel)

def box12112_14_gram44 : Tree 12 := .split 1 0x4285 2 3 (42834451584063) box12112_14_gram45 box12112_14_gram46
private theorem box12112_14_gram44_checked : box12112_14_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram44_run box12112_14_gram44_left_eq box12112_14_gram44_right_eq box12112_14_gram45_checked box12112_14_gram46_checked

def box12112_14_gram34 : Tree 12 := .split 2 0x86736130 2 8 (-90676120585679) box12112_14_gram35 box12112_14_gram44
private theorem box12112_14_gram34_checked : box12112_14_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram34_run box12112_14_gram34_left_eq box12112_14_gram34_right_eq box12112_14_gram35_checked box12112_14_gram44_checked

def box12112_14_gram26 : Tree 12 := .split 1 0x6032 3 6 (-104552166273386) box12112_14_gram27 box12112_14_gram34
private theorem box12112_14_gram26_checked : box12112_14_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram26_run box12112_14_gram26_left_eq box12112_14_gram26_right_eq box12112_14_gram27_checked box12112_14_gram34_checked

private def box12112_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram25_right.bind (run row12112Orientation.signs 8 0x32608673726386326532603221306320))).map Grid.toRows)
private def box12112_14_gram47_run0 : Option (Grid 12) := box12112_14_gram47_run0Rows.map Grid.ofRows
private theorem box12112_14_gram47_run0_eq : (box12112_14_gram25_right.bind (run row12112Orientation.signs 8 0x32608673726386326532603221306320)) = box12112_14_gram47_run0 := by decide +kernel

private theorem box12112_14_gram47_run : box12112_14_gram25_right.bind (run row12112Orientation.signs 8 0x32608673726386326532603221306320) = box12112_14_gram47_run0 :=
  box12112_14_gram47_run0_eq

private def box12112_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram47_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram47_left : Option (Grid 12) := box12112_14_gram47_leftRows.map Grid.ofRows
private theorem box12112_14_gram47_left_eq : splitChild? row12112Orientation.signs box12112_14_gram47_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram47_left := by decide +kernel

private def box12112_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram47_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram47_right : Option (Grid 12) := box12112_14_gram47_rightRows.map Grid.ofRows
private theorem box12112_14_gram47_right_eq : splitChild? row12112Orientation.signs box12112_14_gram47_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram47_right := by decide +kernel

private def box12112_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram47_left.bind (run row12112Orientation.signs 12 0x927692859563659295829372956292719286768372838632))).map Grid.toRows)
private def box12112_14_gram48_run0 : Option (Grid 12) := box12112_14_gram48_run0Rows.map Grid.ofRows
private theorem box12112_14_gram48_run0_eq : (box12112_14_gram47_left.bind (run row12112Orientation.signs 12 0x927692859563659295829372956292719286768372838632)) = box12112_14_gram48_run0 := by decide +kernel

private theorem box12112_14_gram48_run : box12112_14_gram47_left.bind (run row12112Orientation.signs 12 0x927692859563659295829372956292719286768372838632) = box12112_14_gram48_run0 :=
  box12112_14_gram48_run0_eq

def box12112_14_gram48 : Tree 12 := .close 12 0x927692859563659295829372956292719286768372838632
private theorem box12112_14_gram48_checked : box12112_14_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram48_run (by decide +kernel)

private def box12112_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram47_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram49_run0 : Option (Grid 12) := box12112_14_gram49_run0Rows.map Grid.ofRows
private theorem box12112_14_gram49_run0_eq : (box12112_14_gram47_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram49_run0 := by decide +kernel

private theorem box12112_14_gram49_run : box12112_14_gram47_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram49_run0 :=
  box12112_14_gram49_run0_eq

private def box12112_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram49_run0 0 0 2 3 (83813591134645) false).map Grid.toRows)
private def box12112_14_gram49_left : Option (Grid 12) := box12112_14_gram49_leftRows.map Grid.ofRows
private theorem box12112_14_gram49_left_eq : splitChild? row12112Orientation.signs box12112_14_gram49_run0 0 0 2 3 (83813591134645) false = box12112_14_gram49_left := by decide +kernel

private def box12112_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram49_run0 0 0 2 3 (83813591134645) true).map Grid.toRows)
private def box12112_14_gram49_right : Option (Grid 12) := box12112_14_gram49_rightRows.map Grid.ofRows
private theorem box12112_14_gram49_right_eq : splitChild? row12112Orientation.signs box12112_14_gram49_run0 0 0 2 3 (83813591134645) true = box12112_14_gram49_right := by decide +kernel

private def box12112_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram49_left.bind (run row12112Orientation.signs 14 0x92869276928576837283956286328296927172837183918281322130))).map Grid.toRows)
private def box12112_14_gram50_run0 : Option (Grid 12) := box12112_14_gram50_run0Rows.map Grid.ofRows
private theorem box12112_14_gram50_run0_eq : (box12112_14_gram49_left.bind (run row12112Orientation.signs 14 0x92869276928576837283956286328296927172837183918281322130)) = box12112_14_gram50_run0 := by decide +kernel

private theorem box12112_14_gram50_run : box12112_14_gram49_left.bind (run row12112Orientation.signs 14 0x92869276928576837283956286328296927172837183918281322130) = box12112_14_gram50_run0 :=
  box12112_14_gram50_run0_eq

def box12112_14_gram50 : Tree 12 := .close 14 0x92869276928576837283956286328296927172837183918281322130
private theorem box12112_14_gram50_checked : box12112_14_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram50_run (by decide +kernel)

private def box12112_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram49_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130))).map Grid.toRows)
private def box12112_14_gram51_run0 : Option (Grid 12) := box12112_14_gram51_run0Rows.map Grid.ofRows
private theorem box12112_14_gram51_run0_eq : (box12112_14_gram49_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130)) = box12112_14_gram51_run0 := by decide +kernel

private theorem box12112_14_gram51_run : box12112_14_gram49_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130) = box12112_14_gram51_run0 :=
  box12112_14_gram51_run0_eq

def box12112_14_gram51 : Tree 12 := .close 10 0x9286927692857683728395628632653292712130
private theorem box12112_14_gram51_checked : box12112_14_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram51_run (by decide +kernel)

def box12112_14_gram49 : Tree 12 := .split 1 0x7283 2 3 (83813591134645) box12112_14_gram50 box12112_14_gram51
private theorem box12112_14_gram49_checked : box12112_14_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram49_run box12112_14_gram49_left_eq box12112_14_gram49_right_eq box12112_14_gram50_checked box12112_14_gram51_checked

def box12112_14_gram47 : Tree 12 := .split 8 0x32608673726386326532603221306320 2 8 (-90676120585679) box12112_14_gram48 box12112_14_gram49
private theorem box12112_14_gram47_checked : box12112_14_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram47_run box12112_14_gram47_left_eq box12112_14_gram47_right_eq box12112_14_gram48_checked box12112_14_gram49_checked

def box12112_14_gram25 : Tree 12 := .split 0 0x0 2 3 (64522301695346) box12112_14_gram26 box12112_14_gram47
private theorem box12112_14_gram25_checked : box12112_14_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram25_run box12112_14_gram25_left_eq box12112_14_gram25_right_eq box12112_14_gram26_checked box12112_14_gram47_checked

private def box12112_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram24_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_14_gram52_run0 : Option (Grid 12) := box12112_14_gram52_run0Rows.map Grid.ofRows
private theorem box12112_14_gram52_run0_eq : (box12112_14_gram24_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_14_gram52_run0 := by decide +kernel

private theorem box12112_14_gram52_run : box12112_14_gram24_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_14_gram52_run0 :=
  box12112_14_gram52_run0_eq

private def box12112_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram52_run0 0 0 2 3 (64522301695346) false).map Grid.toRows)
private def box12112_14_gram52_left : Option (Grid 12) := box12112_14_gram52_leftRows.map Grid.ofRows
private theorem box12112_14_gram52_left_eq : splitChild? row12112Orientation.signs box12112_14_gram52_run0 0 0 2 3 (64522301695346) false = box12112_14_gram52_left := by decide +kernel

private def box12112_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram52_run0 0 0 2 3 (64522301695346) true).map Grid.toRows)
private def box12112_14_gram52_right : Option (Grid 12) := box12112_14_gram52_rightRows.map Grid.ofRows
private theorem box12112_14_gram52_right_eq : splitChild? row12112Orientation.signs box12112_14_gram52_run0 0 0 2 3 (64522301695346) true = box12112_14_gram52_right := by decide +kernel

private def box12112_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram52_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_14_gram53_run0 : Option (Grid 12) := box12112_14_gram53_run0Rows.map Grid.ofRows
private theorem box12112_14_gram53_run0_eq : (box12112_14_gram52_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_14_gram53_run0 := by decide +kernel

private theorem box12112_14_gram53_run : box12112_14_gram52_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_14_gram53_run0 :=
  box12112_14_gram53_run0_eq

private def box12112_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram53_run0 0 0 3 6 (-104552166273386) false).map Grid.toRows)
private def box12112_14_gram53_left : Option (Grid 12) := box12112_14_gram53_leftRows.map Grid.ofRows
private theorem box12112_14_gram53_left_eq : splitChild? row12112Orientation.signs box12112_14_gram53_run0 0 0 3 6 (-104552166273386) false = box12112_14_gram53_left := by decide +kernel

private def box12112_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram53_run0 0 0 3 6 (-104552166273386) true).map Grid.toRows)
private def box12112_14_gram53_right : Option (Grid 12) := box12112_14_gram53_rightRows.map Grid.ofRows
private theorem box12112_14_gram53_right_eq : splitChild? row12112Orientation.signs box12112_14_gram53_run0 0 0 3 6 (-104552166273386) true = box12112_14_gram53_right := by decide +kernel

private theorem box12112_14_gram54_run : box12112_14_gram53_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram53_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram53_left

private def box12112_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram53_left 0 0 2 8 (-44323107843747) false).map Grid.toRows)
private def box12112_14_gram54_left : Option (Grid 12) := box12112_14_gram54_leftRows.map Grid.ofRows
private theorem box12112_14_gram54_left_eq : splitChild? row12112Orientation.signs box12112_14_gram53_left 0 0 2 8 (-44323107843747) false = box12112_14_gram54_left := by decide +kernel

private def box12112_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram53_left 0 0 2 8 (-44323107843747) true).map Grid.toRows)
private def box12112_14_gram54_right : Option (Grid 12) := box12112_14_gram54_rightRows.map Grid.ofRows
private theorem box12112_14_gram54_right_eq : splitChild? row12112Orientation.signs box12112_14_gram53_left 0 0 2 8 (-44323107843747) true = box12112_14_gram54_right := by decide +kernel

private theorem box12112_14_gram55_run : box12112_14_gram54_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram54_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram54_left

private def box12112_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram54_left 0 0 2 3 (42834451584063) false).map Grid.toRows)
private def box12112_14_gram55_left : Option (Grid 12) := box12112_14_gram55_leftRows.map Grid.ofRows
private theorem box12112_14_gram55_left_eq : splitChild? row12112Orientation.signs box12112_14_gram54_left 0 0 2 3 (42834451584063) false = box12112_14_gram55_left := by decide +kernel

private def box12112_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram54_left 0 0 2 3 (42834451584063) true).map Grid.toRows)
private def box12112_14_gram55_right : Option (Grid 12) := box12112_14_gram55_rightRows.map Grid.ofRows
private theorem box12112_14_gram55_right_eq : splitChild? row12112Orientation.signs box12112_14_gram54_left 0 0 2 3 (42834451584063) true = box12112_14_gram55_right := by decide +kernel

private def box12112_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram55_left.bind (run row12112Orientation.signs 14 0x84318421432121804298928393628132927121808132803272302130))).map Grid.toRows)
private def box12112_14_gram56_run0 : Option (Grid 12) := box12112_14_gram56_run0Rows.map Grid.ofRows
private theorem box12112_14_gram56_run0_eq : (box12112_14_gram55_left.bind (run row12112Orientation.signs 14 0x84318421432121804298928393628132927121808132803272302130)) = box12112_14_gram56_run0 := by decide +kernel

private theorem box12112_14_gram56_run : box12112_14_gram55_left.bind (run row12112Orientation.signs 14 0x84318421432121804298928393628132927121808132803272302130) = box12112_14_gram56_run0 :=
  box12112_14_gram56_run0_eq

def box12112_14_gram56 : Tree 12 := .close 14 0x84318421432121804298928393628132927121808132803272302130
private theorem box12112_14_gram56_checked : box12112_14_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram56_run (by decide +kernel)

private def box12112_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_14_gram57_run0 : Option (Grid 12) := box12112_14_gram57_run0Rows.map Grid.ofRows
private theorem box12112_14_gram57_run0_eq : (box12112_14_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_14_gram57_run0 := by decide +kernel

private theorem box12112_14_gram57_run : box12112_14_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_14_gram57_run0 :=
  box12112_14_gram57_run0_eq

def box12112_14_gram57 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_14_gram57_checked : box12112_14_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram57_run (by decide +kernel)

def box12112_14_gram55 : Tree 12 := .split 0 0x0 2 3 (42834451584063) box12112_14_gram56 box12112_14_gram57
private theorem box12112_14_gram55_checked : box12112_14_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram55_run box12112_14_gram55_left_eq box12112_14_gram55_right_eq box12112_14_gram56_checked box12112_14_gram57_checked

private def box12112_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram54_right.bind (run row12112Orientation.signs 9 0x843184214321218042108132218042858132))).map Grid.toRows)
private def box12112_14_gram58_run0 : Option (Grid 12) := box12112_14_gram58_run0Rows.map Grid.ofRows
private theorem box12112_14_gram58_run0_eq : (box12112_14_gram54_right.bind (run row12112Orientation.signs 9 0x843184214321218042108132218042858132)) = box12112_14_gram58_run0 := by decide +kernel

private theorem box12112_14_gram58_run : box12112_14_gram54_right.bind (run row12112Orientation.signs 9 0x843184214321218042108132218042858132) = box12112_14_gram58_run0 :=
  box12112_14_gram58_run0_eq

def box12112_14_gram58 : Tree 12 := .close 9 0x843184214321218042108132218042858132
private theorem box12112_14_gram58_checked : box12112_14_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram58_run (by decide +kernel)

def box12112_14_gram54 : Tree 12 := .split 0 0x0 2 8 (-44323107843747) box12112_14_gram55 box12112_14_gram58
private theorem box12112_14_gram54_checked : box12112_14_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram54_run box12112_14_gram54_left_eq box12112_14_gram54_right_eq box12112_14_gram55_checked box12112_14_gram58_checked

private def box12112_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram53_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_14_gram59_run0 : Option (Grid 12) := box12112_14_gram59_run0Rows.map Grid.ofRows
private theorem box12112_14_gram59_run0_eq : (box12112_14_gram53_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_14_gram59_run0 := by decide +kernel

private theorem box12112_14_gram59_run : box12112_14_gram53_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_14_gram59_run0 :=
  box12112_14_gram59_run0_eq

private def box12112_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram59_run0 0 0 2 8 (-44323107843747) false).map Grid.toRows)
private def box12112_14_gram59_left : Option (Grid 12) := box12112_14_gram59_leftRows.map Grid.ofRows
private theorem box12112_14_gram59_left_eq : splitChild? row12112Orientation.signs box12112_14_gram59_run0 0 0 2 8 (-44323107843747) false = box12112_14_gram59_left := by decide +kernel

private def box12112_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram59_run0 0 0 2 8 (-44323107843747) true).map Grid.toRows)
private def box12112_14_gram59_right : Option (Grid 12) := box12112_14_gram59_rightRows.map Grid.ofRows
private theorem box12112_14_gram59_right_eq : splitChild? row12112Orientation.signs box12112_14_gram59_run0 0 0 2 8 (-44323107843747) true = box12112_14_gram59_right := by decide +kernel

private theorem box12112_14_gram60_run : box12112_14_gram59_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram59_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram59_left

private def box12112_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram59_left 0 0 2 3 (42834451584063) false).map Grid.toRows)
private def box12112_14_gram60_left : Option (Grid 12) := box12112_14_gram60_leftRows.map Grid.ofRows
private theorem box12112_14_gram60_left_eq : splitChild? row12112Orientation.signs box12112_14_gram59_left 0 0 2 3 (42834451584063) false = box12112_14_gram60_left := by decide +kernel

private def box12112_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram59_left 0 0 2 3 (42834451584063) true).map Grid.toRows)
private def box12112_14_gram60_right : Option (Grid 12) := box12112_14_gram60_rightRows.map Grid.ofRows
private theorem box12112_14_gram60_right_eq : splitChild? row12112Orientation.signs box12112_14_gram59_left 0 0 2 3 (42834451584063) true = box12112_14_gram60_right := by decide +kernel

private def box12112_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130))).map Grid.toRows)
private def box12112_14_gram61_run0 : Option (Grid 12) := box12112_14_gram61_run0Rows.map Grid.ofRows
private theorem box12112_14_gram61_run0_eq : (box12112_14_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130)) = box12112_14_gram61_run0 := by decide +kernel

private theorem box12112_14_gram61_run : box12112_14_gram60_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130) = box12112_14_gram61_run0 :=
  box12112_14_gram61_run0_eq

def box12112_14_gram61 : Tree 12 := .close 13 0x4321429842859283438184212180429893869286863281322130
private theorem box12112_14_gram61_checked : box12112_14_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram61_run (by decide +kernel)

private def box12112_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_14_gram62_run0 : Option (Grid 12) := box12112_14_gram62_run0Rows.map Grid.ofRows
private theorem box12112_14_gram62_run0_eq : (box12112_14_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_14_gram62_run0 := by decide +kernel

private theorem box12112_14_gram62_run : box12112_14_gram60_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_14_gram62_run0 :=
  box12112_14_gram62_run0_eq

def box12112_14_gram62 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_14_gram62_checked : box12112_14_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram62_run (by decide +kernel)

def box12112_14_gram60 : Tree 12 := .split 0 0x0 2 3 (42834451584063) box12112_14_gram61 box12112_14_gram62
private theorem box12112_14_gram60_checked : box12112_14_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram60_run box12112_14_gram60_left_eq box12112_14_gram60_right_eq box12112_14_gram61_checked box12112_14_gram62_checked

private def box12112_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram59_right.bind (run row12112Orientation.signs 9 0x843184214321218042108132218042858132))).map Grid.toRows)
private def box12112_14_gram63_run0 : Option (Grid 12) := box12112_14_gram63_run0Rows.map Grid.ofRows
private theorem box12112_14_gram63_run0_eq : (box12112_14_gram59_right.bind (run row12112Orientation.signs 9 0x843184214321218042108132218042858132)) = box12112_14_gram63_run0 := by decide +kernel

private theorem box12112_14_gram63_run : box12112_14_gram59_right.bind (run row12112Orientation.signs 9 0x843184214321218042108132218042858132) = box12112_14_gram63_run0 :=
  box12112_14_gram63_run0_eq

def box12112_14_gram63 : Tree 12 := .close 9 0x843184214321218042108132218042858132
private theorem box12112_14_gram63_checked : box12112_14_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram63_run (by decide +kernel)

def box12112_14_gram59 : Tree 12 := .split 2 0x86526532 2 8 (-44323107843747) box12112_14_gram60 box12112_14_gram63
private theorem box12112_14_gram59_checked : box12112_14_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram59_run box12112_14_gram59_left_eq box12112_14_gram59_right_eq box12112_14_gram60_checked box12112_14_gram63_checked

def box12112_14_gram53 : Tree 12 := .split 1 0x2130 3 6 (-104552166273386) box12112_14_gram54 box12112_14_gram59
private theorem box12112_14_gram53_checked : box12112_14_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram53_run box12112_14_gram53_left_eq box12112_14_gram53_right_eq box12112_14_gram54_checked box12112_14_gram59_checked

private def box12112_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram52_right.bind (run row12112Orientation.signs 14 0x80418431403143214021428584214210813232602130603232606032))).map Grid.toRows)
private def box12112_14_gram64_run0 : Option (Grid 12) := box12112_14_gram64_run0Rows.map Grid.ofRows
private theorem box12112_14_gram64_run0_eq : (box12112_14_gram52_right.bind (run row12112Orientation.signs 14 0x80418431403143214021428584214210813232602130603232606032)) = box12112_14_gram64_run0 := by decide +kernel

private theorem box12112_14_gram64_run : box12112_14_gram52_right.bind (run row12112Orientation.signs 14 0x80418431403143214021428584214210813232602130603232606032) = box12112_14_gram64_run0 :=
  box12112_14_gram64_run0_eq

def box12112_14_gram64 : Tree 12 := .close 14 0x80418431403143214021428584214210813232602130603232606032
private theorem box12112_14_gram64_checked : box12112_14_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram64_run (by decide +kernel)

def box12112_14_gram52 : Tree 12 := .split 1 0x4285 2 3 (64522301695346) box12112_14_gram53 box12112_14_gram64
private theorem box12112_14_gram52_checked : box12112_14_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram52_run box12112_14_gram52_left_eq box12112_14_gram52_right_eq box12112_14_gram53_checked box12112_14_gram64_checked

def box12112_14_gram24 : Tree 12 := .split 1 0x7263 2 8 (-67499614214713) box12112_14_gram25 box12112_14_gram52
private theorem box12112_14_gram24_checked : box12112_14_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram24_run box12112_14_gram24_left_eq box12112_14_gram24_right_eq box12112_14_gram25_checked box12112_14_gram52_checked

def box12112_14_gram20 : Tree 12 := .split 0 0x0 3 6 (-128483767712916) box12112_14_gram21 box12112_14_gram24
private theorem box12112_14_gram20_checked : box12112_14_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram20_run box12112_14_gram20_left_eq box12112_14_gram20_right_eq box12112_14_gram21_checked box12112_14_gram24_checked

def box12112_14_gram2 : Tree 12 := .split 4 0x2130326060323260 2 8 (-113852626956645) box12112_14_gram3 box12112_14_gram20
theorem box12112_14_gram2_checked : box12112_14_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram2_run box12112_14_gram2_left_eq box12112_14_gram2_right_eq box12112_14_gram3_checked box12112_14_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
