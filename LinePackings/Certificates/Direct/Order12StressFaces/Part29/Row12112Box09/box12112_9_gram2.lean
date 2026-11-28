module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram1_left.bind (run row12112Orientation.signs 5 0x3260213060323260b263))).map Grid.toRows)
private def box12112_9_gram2_run0 : Option (Grid 12) := box12112_9_gram2_run0Rows.map Grid.ofRows
private theorem box12112_9_gram2_run0_eq : (box12112_9_gram1_left.bind (run row12112Orientation.signs 5 0x3260213060323260b263)) = box12112_9_gram2_run0 := by decide +kernel

private theorem box12112_9_gram2_run : box12112_9_gram1_left.bind (run row12112Orientation.signs 5 0x3260213060323260b263) = box12112_9_gram2_run0 :=
  box12112_9_gram2_run0_eq

private def box12112_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram2_run0 0 0 2 8 (-112039533656831) false).map Grid.toRows)
private def box12112_9_gram2_left : Option (Grid 12) := box12112_9_gram2_leftRows.map Grid.ofRows
private theorem box12112_9_gram2_left_eq : splitChild? row12112Orientation.signs box12112_9_gram2_run0 0 0 2 8 (-112039533656831) false = box12112_9_gram2_left := by decide +kernel

private def box12112_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram2_run0 0 0 2 8 (-112039533656831) true).map Grid.toRows)
private def box12112_9_gram2_right : Option (Grid 12) := box12112_9_gram2_rightRows.map Grid.ofRows
private theorem box12112_9_gram2_right_eq : splitChild? row12112Orientation.signs box12112_9_gram2_run0 0 0 2 8 (-112039533656831) true = box12112_9_gram2_right := by decide +kernel

private def box12112_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram3_run0 : Option (Grid 12) := box12112_9_gram3_run0Rows.map Grid.ofRows
private theorem box12112_9_gram3_run0_eq : (box12112_9_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram3_run0 := by decide +kernel

private theorem box12112_9_gram3_run : box12112_9_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram3_run0 :=
  box12112_9_gram3_run0_eq

private def box12112_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram3_run0 0 0 3 6 (-131358374206458) false).map Grid.toRows)
private def box12112_9_gram3_left : Option (Grid 12) := box12112_9_gram3_leftRows.map Grid.ofRows
private theorem box12112_9_gram3_left_eq : splitChild? row12112Orientation.signs box12112_9_gram3_run0 0 0 3 6 (-131358374206458) false = box12112_9_gram3_left := by decide +kernel

private def box12112_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram3_run0 0 0 3 6 (-131358374206458) true).map Grid.toRows)
private def box12112_9_gram3_right : Option (Grid 12) := box12112_9_gram3_rightRows.map Grid.ofRows
private theorem box12112_9_gram3_right_eq : splitChild? row12112Orientation.signs box12112_9_gram3_run0 0 0 3 6 (-131358374206458) true = box12112_9_gram3_right := by decide +kernel

private def box12112_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram3_left.bind (run row12112Orientation.signs 14 0x92767683639872989287928693767683728386738273726386323260))).map Grid.toRows)
private def box12112_9_gram4_run0 : Option (Grid 12) := box12112_9_gram4_run0Rows.map Grid.ofRows
private theorem box12112_9_gram4_run0_eq : (box12112_9_gram3_left.bind (run row12112Orientation.signs 14 0x92767683639872989287928693767683728386738273726386323260)) = box12112_9_gram4_run0 := by decide +kernel

private theorem box12112_9_gram4_run : box12112_9_gram3_left.bind (run row12112Orientation.signs 14 0x92767683639872989287928693767683728386738273726386323260) = box12112_9_gram4_run0 :=
  box12112_9_gram4_run0_eq

def box12112_9_gram4 : Tree 12 := .close 14 0x92767683639872989287928693767683728386738273726386323260
private theorem box12112_9_gram4_checked : box12112_9_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram4_run (by decide +kernel)

private def box12112_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_9_gram5_run0 : Option (Grid 12) := box12112_9_gram5_run0Rows.map Grid.ofRows
private theorem box12112_9_gram5_run0_eq : (box12112_9_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_9_gram5_run0 := by decide +kernel

private theorem box12112_9_gram5_run : box12112_9_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_9_gram5_run0 :=
  box12112_9_gram5_run0_eq

private def box12112_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram5_run0 0 0 2 8 (-158837298165004) false).map Grid.toRows)
private def box12112_9_gram5_left : Option (Grid 12) := box12112_9_gram5_leftRows.map Grid.ofRows
private theorem box12112_9_gram5_left_eq : splitChild? row12112Orientation.signs box12112_9_gram5_run0 0 0 2 8 (-158837298165004) false = box12112_9_gram5_left := by decide +kernel

private def box12112_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram5_run0 0 0 2 8 (-158837298165004) true).map Grid.toRows)
private def box12112_9_gram5_right : Option (Grid 12) := box12112_9_gram5_rightRows.map Grid.ofRows
private theorem box12112_9_gram5_right_eq : splitChild? row12112Orientation.signs box12112_9_gram5_run0 0 0 2 8 (-158837298165004) true = box12112_9_gram5_right := by decide +kernel

private def box12112_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram5_left.bind (run row12112Orientation.signs 19 0x9276976372639372637276329271213032107298219772969276928576837283827386323280))).map Grid.toRows)
private def box12112_9_gram6_run0 : Option (Grid 12) := box12112_9_gram6_run0Rows.map Grid.ofRows
private theorem box12112_9_gram6_run0_eq : (box12112_9_gram5_left.bind (run row12112Orientation.signs 19 0x9276976372639372637276329271213032107298219772969276928576837283827386323280)) = box12112_9_gram6_run0 := by decide +kernel

private theorem box12112_9_gram6_run : box12112_9_gram5_left.bind (run row12112Orientation.signs 19 0x9276976372639372637276329271213032107298219772969276928576837283827386323280) = box12112_9_gram6_run0 :=
  box12112_9_gram6_run0_eq

def box12112_9_gram6 : Tree 12 := .close 19 0x9276976372639372637276329271213032107298219772969276928576837283827386323280
private theorem box12112_9_gram6_checked : box12112_9_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram6_run (by decide +kernel)

private theorem box12112_9_gram7_run : box12112_9_gram5_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram5_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram5_right

private def box12112_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram5_right 0 0 2 3 (62269819786480) false).map Grid.toRows)
private def box12112_9_gram7_left : Option (Grid 12) := box12112_9_gram7_leftRows.map Grid.ofRows
private theorem box12112_9_gram7_left_eq : splitChild? row12112Orientation.signs box12112_9_gram5_right 0 0 2 3 (62269819786480) false = box12112_9_gram7_left := by decide +kernel

private def box12112_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram5_right 0 0 2 3 (62269819786480) true).map Grid.toRows)
private def box12112_9_gram7_right : Option (Grid 12) := box12112_9_gram7_rightRows.map Grid.ofRows
private theorem box12112_9_gram7_right_eq : splitChild? row12112Orientation.signs box12112_9_gram5_right 0 0 2 3 (62269819786480) true = box12112_9_gram7_right := by decide +kernel

private def box12112_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_9_gram8_run0 : Option (Grid 12) := box12112_9_gram8_run0Rows.map Grid.ofRows
private theorem box12112_9_gram8_run0_eq : (box12112_9_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_9_gram8_run0 := by decide +kernel

private theorem box12112_9_gram8_run : box12112_9_gram7_left.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_9_gram8_run0 :=
  box12112_9_gram8_run0_eq

private def box12112_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram8_run0 0 0 3 6 (-107287414429341) false).map Grid.toRows)
private def box12112_9_gram8_left : Option (Grid 12) := box12112_9_gram8_leftRows.map Grid.ofRows
private theorem box12112_9_gram8_left_eq : splitChild? row12112Orientation.signs box12112_9_gram8_run0 0 0 3 6 (-107287414429341) false = box12112_9_gram8_left := by decide +kernel

private def box12112_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram8_run0 0 0 3 6 (-107287414429341) true).map Grid.toRows)
private def box12112_9_gram8_right : Option (Grid 12) := box12112_9_gram8_rightRows.map Grid.ofRows
private theorem box12112_9_gram8_right_eq : splitChild? row12112Orientation.signs box12112_9_gram8_run0 0 0 3 6 (-107287414429341) true = box12112_9_gram8_right := by decide +kernel

private def box12112_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_9_gram9_run0 : Option (Grid 12) := box12112_9_gram9_run0Rows.map Grid.ofRows
private theorem box12112_9_gram9_run0_eq : (box12112_9_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_9_gram9_run0 := by decide +kernel

private theorem box12112_9_gram9_run : box12112_9_gram8_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_9_gram9_run0 :=
  box12112_9_gram9_run0_eq

private def box12112_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram9_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram9_left : Option (Grid 12) := box12112_9_gram9_leftRows.map Grid.ofRows
private theorem box12112_9_gram9_left_eq : splitChild? row12112Orientation.signs box12112_9_gram9_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram9_left := by decide +kernel

private def box12112_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram9_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram9_right : Option (Grid 12) := box12112_9_gram9_rightRows.map Grid.ofRows
private theorem box12112_9_gram9_right_eq : splitChild? row12112Orientation.signs box12112_9_gram9_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram9_right := by decide +kernel

private def box12112_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram9_left.bind (run row12112Orientation.signs 9 0x972121303210729821979276768372838632))).map Grid.toRows)
private def box12112_9_gram10_run0 : Option (Grid 12) := box12112_9_gram10_run0Rows.map Grid.ofRows
private theorem box12112_9_gram10_run0_eq : (box12112_9_gram9_left.bind (run row12112Orientation.signs 9 0x972121303210729821979276768372838632)) = box12112_9_gram10_run0 := by decide +kernel

private theorem box12112_9_gram10_run : box12112_9_gram9_left.bind (run row12112Orientation.signs 9 0x972121303210729821979276768372838632) = box12112_9_gram10_run0 :=
  box12112_9_gram10_run0_eq

def box12112_9_gram10 : Tree 12 := .close 9 0x972121303210729821979276768372838632
private theorem box12112_9_gram10_checked : box12112_9_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram10_run (by decide +kernel)

private def box12112_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram9_right.bind (run row12112Orientation.signs 6 0x639886739362639893629286))).map Grid.toRows)
private def box12112_9_gram11_run0 : Option (Grid 12) := box12112_9_gram11_run0Rows.map Grid.ofRows
private theorem box12112_9_gram11_run0_eq : (box12112_9_gram9_right.bind (run row12112Orientation.signs 6 0x639886739362639893629286)) = box12112_9_gram11_run0 := by decide +kernel

private theorem box12112_9_gram11_run : box12112_9_gram9_right.bind (run row12112Orientation.signs 6 0x639886739362639893629286) = box12112_9_gram11_run0 :=
  box12112_9_gram11_run0_eq

def box12112_9_gram11 : Tree 12 := .close 6 0x639886739362639893629286
private theorem box12112_9_gram11_checked : box12112_9_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram11_run (by decide +kernel)

def box12112_9_gram9 : Tree 12 := .split 3 0x867372638632 2 8 (-135438415910918) box12112_9_gram10 box12112_9_gram11
private theorem box12112_9_gram9_checked : box12112_9_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram9_run box12112_9_gram9_left_eq box12112_9_gram9_right_eq box12112_9_gram10_checked box12112_9_gram11_checked

private def box12112_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram8_right.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_9_gram12_run0 : Option (Grid 12) := box12112_9_gram12_run0Rows.map Grid.ofRows
private theorem box12112_9_gram12_run0_eq : (box12112_9_gram8_right.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_9_gram12_run0 := by decide +kernel

private theorem box12112_9_gram12_run : box12112_9_gram8_right.bind (run row12112Orientation.signs 2 0x86736532) = box12112_9_gram12_run0 :=
  box12112_9_gram12_run0_eq

private def box12112_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram12_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram12_left : Option (Grid 12) := box12112_9_gram12_leftRows.map Grid.ofRows
private theorem box12112_9_gram12_left_eq : splitChild? row12112Orientation.signs box12112_9_gram12_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram12_left := by decide +kernel

private def box12112_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram12_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram12_right : Option (Grid 12) := box12112_9_gram12_rightRows.map Grid.ofRows
private theorem box12112_9_gram12_right_eq : splitChild? row12112Orientation.signs box12112_9_gram12_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram12_right := by decide +kernel

private def box12112_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram12_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632))).map Grid.toRows)
private def box12112_9_gram13_run0 : Option (Grid 12) := box12112_9_gram13_run0Rows.map Grid.ofRows
private theorem box12112_9_gram13_run0_eq : (box12112_9_gram12_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632)) = box12112_9_gram13_run0 := by decide +kernel

private theorem box12112_9_gram13_run : box12112_9_gram12_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293629271728365828632) = box12112_9_gram13_run0 :=
  box12112_9_gram13_run0_eq

def box12112_9_gram13 : Tree 12 := .close 10 0x6398867363989365958293629271728365828632
private theorem box12112_9_gram13_checked : box12112_9_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram13_run (by decide +kernel)

private theorem box12112_9_gram14_run : box12112_9_gram12_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram12_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram12_right

private def box12112_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram12_right 0 0 2 3 (40356912213482) false).map Grid.toRows)
private def box12112_9_gram14_left : Option (Grid 12) := box12112_9_gram14_leftRows.map Grid.ofRows
private theorem box12112_9_gram14_left_eq : splitChild? row12112Orientation.signs box12112_9_gram12_right 0 0 2 3 (40356912213482) false = box12112_9_gram14_left := by decide +kernel

private def box12112_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram12_right 0 0 2 3 (40356912213482) true).map Grid.toRows)
private def box12112_9_gram14_right : Option (Grid 12) := box12112_9_gram14_rightRows.map Grid.ofRows
private theorem box12112_9_gram14_right_eq : splitChild? row12112Orientation.signs box12112_9_gram12_right 0 0 2 3 (40356912213482) true = box12112_9_gram14_right := by decide +kernel

private def box12112_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram14_left.bind (run row12112Orientation.signs 10 0x8296928595636532639893628632927172832130))).map Grid.toRows)
private def box12112_9_gram15_run0 : Option (Grid 12) := box12112_9_gram15_run0Rows.map Grid.ofRows
private theorem box12112_9_gram15_run0_eq : (box12112_9_gram14_left.bind (run row12112Orientation.signs 10 0x8296928595636532639893628632927172832130)) = box12112_9_gram15_run0 := by decide +kernel

private theorem box12112_9_gram15_run : box12112_9_gram14_left.bind (run row12112Orientation.signs 10 0x8296928595636532639893628632927172832130) = box12112_9_gram15_run0 :=
  box12112_9_gram15_run0_eq

def box12112_9_gram15 : Tree 12 := .close 10 0x8296928595636532639893628632927172832130
private theorem box12112_9_gram15_checked : box12112_9_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram15_run (by decide +kernel)

private def box12112_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram14_right.bind (run row12112Orientation.signs 13 0x6593956395829562936265326398829692869362863292712130))).map Grid.toRows)
private def box12112_9_gram16_run0 : Option (Grid 12) := box12112_9_gram16_run0Rows.map Grid.ofRows
private theorem box12112_9_gram16_run0_eq : (box12112_9_gram14_right.bind (run row12112Orientation.signs 13 0x6593956395829562936265326398829692869362863292712130)) = box12112_9_gram16_run0 := by decide +kernel

private theorem box12112_9_gram16_run : box12112_9_gram14_right.bind (run row12112Orientation.signs 13 0x6593956395829562936265326398829692869362863292712130) = box12112_9_gram16_run0 :=
  box12112_9_gram16_run0_eq

def box12112_9_gram16 : Tree 12 := .close 13 0x6593956395829562936265326398829692869362863292712130
private theorem box12112_9_gram16_checked : box12112_9_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram16_run (by decide +kernel)

def box12112_9_gram14 : Tree 12 := .split 0 0x0 2 3 (40356912213482) box12112_9_gram15 box12112_9_gram16
private theorem box12112_9_gram14_checked : box12112_9_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram14_run box12112_9_gram14_left_eq box12112_9_gram14_right_eq box12112_9_gram15_checked box12112_9_gram16_checked

def box12112_9_gram12 : Tree 12 := .split 2 0x86736532 2 8 (-135438415910918) box12112_9_gram13 box12112_9_gram14
private theorem box12112_9_gram12_checked : box12112_9_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram12_run box12112_9_gram12_left_eq box12112_9_gram12_right_eq box12112_9_gram13_checked box12112_9_gram14_checked

def box12112_9_gram8 : Tree 12 := .split 3 0x927172832130 3 6 (-107287414429341) box12112_9_gram9 box12112_9_gram12
private theorem box12112_9_gram8_checked : box12112_9_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram8_run box12112_9_gram8_left_eq box12112_9_gram8_right_eq box12112_9_gram9_checked box12112_9_gram12_checked

private def box12112_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_9_gram17_run0 : Option (Grid 12) := box12112_9_gram17_run0Rows.map Grid.ofRows
private theorem box12112_9_gram17_run0_eq : (box12112_9_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_9_gram17_run0 := by decide +kernel

private theorem box12112_9_gram17_run : box12112_9_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_9_gram17_run0 :=
  box12112_9_gram17_run0_eq

def box12112_9_gram17 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_9_gram17_checked : box12112_9_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram17_run (by decide +kernel)

def box12112_9_gram7 : Tree 12 := .split 0 0x0 2 3 (62269819786480) box12112_9_gram8 box12112_9_gram17
private theorem box12112_9_gram7_checked : box12112_9_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram7_run box12112_9_gram7_left_eq box12112_9_gram7_right_eq box12112_9_gram8_checked box12112_9_gram17_checked

def box12112_9_gram5 : Tree 12 := .split 1 0x7263 2 8 (-158837298165004) box12112_9_gram6 box12112_9_gram7
private theorem box12112_9_gram5_checked : box12112_9_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram5_run box12112_9_gram5_left_eq box12112_9_gram5_right_eq box12112_9_gram6_checked box12112_9_gram7_checked

def box12112_9_gram3 : Tree 12 := .split 1 0x7283 3 6 (-131358374206458) box12112_9_gram4 box12112_9_gram5
private theorem box12112_9_gram3_checked : box12112_9_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram3_run box12112_9_gram3_left_eq box12112_9_gram3_right_eq box12112_9_gram4_checked box12112_9_gram5_checked

private theorem box12112_9_gram18_run : box12112_9_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram2_right

private def box12112_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram2_right 0 0 3 6 (-131358374206458) false).map Grid.toRows)
private def box12112_9_gram18_left : Option (Grid 12) := box12112_9_gram18_leftRows.map Grid.ofRows
private theorem box12112_9_gram18_left_eq : splitChild? row12112Orientation.signs box12112_9_gram2_right 0 0 3 6 (-131358374206458) false = box12112_9_gram18_left := by decide +kernel

private def box12112_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram2_right 0 0 3 6 (-131358374206458) true).map Grid.toRows)
private def box12112_9_gram18_right : Option (Grid 12) := box12112_9_gram18_rightRows.map Grid.ofRows
private theorem box12112_9_gram18_right_eq : splitChild? row12112Orientation.signs box12112_9_gram2_right 0 0 3 6 (-131358374206458) true = box12112_9_gram18_right := by decide +kernel

private def box12112_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram18_left.bind (run row12112Orientation.signs 32 0x63988673864063988673807370638431403143106398438140314310867381634381403161304310639886738163438140316130639886738163603243816130639886738163936261306398867363988673326086306398867393626032326086306398936260323260863092b686736173b26360323260))).map Grid.toRows)
private def box12112_9_gram19_run0 : Option (Grid 12) := box12112_9_gram19_run0Rows.map Grid.ofRows
private theorem box12112_9_gram19_run0_eq : (box12112_9_gram18_left.bind (run row12112Orientation.signs 32 0x63988673864063988673807370638431403143106398438140314310867381634381403161304310639886738163438140316130639886738163603243816130639886738163936261306398867363988673326086306398867393626032326086306398936260323260863092b686736173b26360323260)) = box12112_9_gram19_run0 := by decide +kernel

private def box12112_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram19_run0.bind (run row12112Orientation.signs 28 0x6398867386406398867380737063843140314310639843814031431086738163438140316130431063988673816343814031613063988673))).map Grid.toRows)
private def box12112_9_gram19_run32 : Option (Grid 12) := box12112_9_gram19_run32Rows.map Grid.ofRows
private theorem box12112_9_gram19_run32_eq : (box12112_9_gram19_run0.bind (run row12112Orientation.signs 28 0x6398867386406398867380737063843140314310639843814031431086738163438140316130431063988673816343814031613063988673)) = box12112_9_gram19_run32 := by decide +kernel

private theorem box12112_9_gram19_run : box12112_9_gram18_left.bind (run row12112Orientation.signs 60 0x63988673864063988673807370638431403143106398438140314310867381634381403161304310639886738163438140316130639886738163603243816130639886738163936261306398867363988673326086306398867393626032326086306398936260323260863092b686736173b26360323260) = box12112_9_gram19_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x63988673864063988673807370638431403143106398438140314310867381634381403161304310639886738163438140316130639886738163603243816130639886738163936261306398867363988673326086306398867393626032326086306398936260323260863092b686736173b26360323260 box12112_9_gram19_run0_eq (box12112_9_gram19_run32_eq)

def box12112_9_gram19 : Tree 12 := .close 60 0x63988673864063988673807370638431403143106398438140314310867381634381403161304310639886738163438140316130639886738163603243816130639886738163936261306398867363988673326086306398867393626032326086306398936260323260863092b686736173b26360323260
private theorem box12112_9_gram19_checked : box12112_9_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram19_run (by decide +kernel)

private def box12112_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram18_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_9_gram20_run0 : Option (Grid 12) := box12112_9_gram20_run0Rows.map Grid.ofRows
private theorem box12112_9_gram20_run0_eq : (box12112_9_gram18_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_9_gram20_run0 := by decide +kernel

private theorem box12112_9_gram20_run : box12112_9_gram18_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_9_gram20_run0 :=
  box12112_9_gram20_run0_eq

private def box12112_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram20_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram20_left : Option (Grid 12) := box12112_9_gram20_leftRows.map Grid.ofRows
private theorem box12112_9_gram20_left_eq : splitChild? row12112Orientation.signs box12112_9_gram20_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram20_left := by decide +kernel

private def box12112_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram20_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram20_right : Option (Grid 12) := box12112_9_gram20_rightRows.map Grid.ofRows
private theorem box12112_9_gram20_right_eq : splitChild? row12112Orientation.signs box12112_9_gram20_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram20_right := by decide +kernel

private theorem box12112_9_gram21_run : box12112_9_gram20_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram20_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram20_left

private def box12112_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram20_left 0 0 2 3 (62269819786480) false).map Grid.toRows)
private def box12112_9_gram21_left : Option (Grid 12) := box12112_9_gram21_leftRows.map Grid.ofRows
private theorem box12112_9_gram21_left_eq : splitChild? row12112Orientation.signs box12112_9_gram20_left 0 0 2 3 (62269819786480) false = box12112_9_gram21_left := by decide +kernel

private def box12112_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram20_left 0 0 2 3 (62269819786480) true).map Grid.toRows)
private def box12112_9_gram21_right : Option (Grid 12) := box12112_9_gram21_rightRows.map Grid.ofRows
private theorem box12112_9_gram21_right_eq : splitChild? row12112Orientation.signs box12112_9_gram20_left 0 0 2 3 (62269819786480) true = box12112_9_gram21_right := by decide +kernel

private def box12112_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram21_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_9_gram22_run0 : Option (Grid 12) := box12112_9_gram22_run0Rows.map Grid.ofRows
private theorem box12112_9_gram22_run0_eq : (box12112_9_gram21_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_9_gram22_run0 := by decide +kernel

private theorem box12112_9_gram22_run : box12112_9_gram21_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_9_gram22_run0 :=
  box12112_9_gram22_run0_eq

private def box12112_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram22_run0 0 0 3 6 (-107287414429341) false).map Grid.toRows)
private def box12112_9_gram22_left : Option (Grid 12) := box12112_9_gram22_leftRows.map Grid.ofRows
private theorem box12112_9_gram22_left_eq : splitChild? row12112Orientation.signs box12112_9_gram22_run0 0 0 3 6 (-107287414429341) false = box12112_9_gram22_left := by decide +kernel

private def box12112_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram22_run0 0 0 3 6 (-107287414429341) true).map Grid.toRows)
private def box12112_9_gram22_right : Option (Grid 12) := box12112_9_gram22_rightRows.map Grid.ofRows
private theorem box12112_9_gram22_right_eq : splitChild? row12112Orientation.signs box12112_9_gram22_run0 0 0 3 6 (-107287414429341) true = box12112_9_gram22_right := by decide +kernel

private def box12112_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram22_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_9_gram23_run0 : Option (Grid 12) := box12112_9_gram23_run0Rows.map Grid.ofRows
private theorem box12112_9_gram23_run0_eq : (box12112_9_gram22_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_9_gram23_run0 := by decide +kernel

private theorem box12112_9_gram23_run : box12112_9_gram22_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_9_gram23_run0 :=
  box12112_9_gram23_run0_eq

private def box12112_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram23_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram23_left : Option (Grid 12) := box12112_9_gram23_leftRows.map Grid.ofRows
private theorem box12112_9_gram23_left_eq : splitChild? row12112Orientation.signs box12112_9_gram23_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram23_left := by decide +kernel

private def box12112_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram23_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram23_right : Option (Grid 12) := box12112_9_gram23_rightRows.map Grid.ofRows
private theorem box12112_9_gram23_right_eq : splitChild? row12112Orientation.signs box12112_9_gram23_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram23_right := by decide +kernel

private def box12112_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram23_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram24_run0 : Option (Grid 12) := box12112_9_gram24_run0Rows.map Grid.ofRows
private theorem box12112_9_gram24_run0_eq : (box12112_9_gram23_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram24_run0 := by decide +kernel

private theorem box12112_9_gram24_run : box12112_9_gram23_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram24_run0 :=
  box12112_9_gram24_run0_eq

private def box12112_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram24_run0 0 0 2 3 (40356912213482) false).map Grid.toRows)
private def box12112_9_gram24_left : Option (Grid 12) := box12112_9_gram24_leftRows.map Grid.ofRows
private theorem box12112_9_gram24_left_eq : splitChild? row12112Orientation.signs box12112_9_gram24_run0 0 0 2 3 (40356912213482) false = box12112_9_gram24_left := by decide +kernel

private def box12112_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram24_run0 0 0 2 3 (40356912213482) true).map Grid.toRows)
private def box12112_9_gram24_right : Option (Grid 12) := box12112_9_gram24_rightRows.map Grid.ofRows
private theorem box12112_9_gram24_right_eq : splitChild? row12112Orientation.signs box12112_9_gram24_run0 0 0 2 3 (40356912213482) true = box12112_9_gram24_right := by decide +kernel

private def box12112_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram24_left.bind (run row12112Orientation.signs 7 0x8296928393629287928672838632))).map Grid.toRows)
private def box12112_9_gram25_run0 : Option (Grid 12) := box12112_9_gram25_run0Rows.map Grid.ofRows
private theorem box12112_9_gram25_run0_eq : (box12112_9_gram24_left.bind (run row12112Orientation.signs 7 0x8296928393629287928672838632)) = box12112_9_gram25_run0 := by decide +kernel

private theorem box12112_9_gram25_run : box12112_9_gram24_left.bind (run row12112Orientation.signs 7 0x8296928393629287928672838632) = box12112_9_gram25_run0 :=
  box12112_9_gram25_run0_eq

def box12112_9_gram25 : Tree 12 := .close 7 0x8296928393629287928672838632
private theorem box12112_9_gram25_checked : box12112_9_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram25_run (by decide +kernel)

private def box12112_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram24_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130))).map Grid.toRows)
private def box12112_9_gram26_run0 : Option (Grid 12) := box12112_9_gram26_run0Rows.map Grid.ofRows
private theorem box12112_9_gram26_run0_eq : (box12112_9_gram24_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130)) = box12112_9_gram26_run0 := by decide +kernel

private theorem box12112_9_gram26_run : box12112_9_gram24_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130) = box12112_9_gram26_run0 :=
  box12112_9_gram26_run0_eq

def box12112_9_gram26 : Tree 12 := .close 7 0x2087729692867683863292712130
private theorem box12112_9_gram26_checked : box12112_9_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram26_run (by decide +kernel)

def box12112_9_gram24 : Tree 12 := .split 1 0x7283 2 3 (40356912213482) box12112_9_gram25 box12112_9_gram26
private theorem box12112_9_gram24_checked : box12112_9_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram24_run box12112_9_gram24_left_eq box12112_9_gram24_right_eq box12112_9_gram25_checked box12112_9_gram26_checked

private theorem box12112_9_gram27_run : box12112_9_gram23_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram23_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram23_right

private def box12112_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram23_right 0 0 2 3 (40356912213482) false).map Grid.toRows)
private def box12112_9_gram27_left : Option (Grid 12) := box12112_9_gram27_leftRows.map Grid.ofRows
private theorem box12112_9_gram27_left_eq : splitChild? row12112Orientation.signs box12112_9_gram23_right 0 0 2 3 (40356912213482) false = box12112_9_gram27_left := by decide +kernel

private def box12112_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram23_right 0 0 2 3 (40356912213482) true).map Grid.toRows)
private def box12112_9_gram27_right : Option (Grid 12) := box12112_9_gram27_rightRows.map Grid.ofRows
private theorem box12112_9_gram27_right_eq : splitChild? row12112Orientation.signs box12112_9_gram23_right 0 0 2 3 (40356912213482) true = box12112_9_gram27_right := by decide +kernel

private def box12112_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram27_left.bind (run row12112Orientation.signs 11 0x96839382863263988296928393629287928672838632))).map Grid.toRows)
private def box12112_9_gram28_run0 : Option (Grid 12) := box12112_9_gram28_run0Rows.map Grid.ofRows
private theorem box12112_9_gram28_run0_eq : (box12112_9_gram27_left.bind (run row12112Orientation.signs 11 0x96839382863263988296928393629287928672838632)) = box12112_9_gram28_run0 := by decide +kernel

private theorem box12112_9_gram28_run : box12112_9_gram27_left.bind (run row12112Orientation.signs 11 0x96839382863263988296928393629287928672838632) = box12112_9_gram28_run0 :=
  box12112_9_gram28_run0_eq

def box12112_9_gram28 : Tree 12 := .close 11 0x96839382863263988296928393629287928672838632
private theorem box12112_9_gram28_checked : box12112_9_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram28_run (by decide +kernel)

private def box12112_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram27_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130))).map Grid.toRows)
private def box12112_9_gram29_run0 : Option (Grid 12) := box12112_9_gram29_run0Rows.map Grid.ofRows
private theorem box12112_9_gram29_run0_eq : (box12112_9_gram27_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130)) = box12112_9_gram29_run0 := by decide +kernel

private theorem box12112_9_gram29_run : box12112_9_gram27_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130) = box12112_9_gram29_run0 :=
  box12112_9_gram29_run0_eq

def box12112_9_gram29 : Tree 12 := .close 8 0x82969283936292719286728386322130
private theorem box12112_9_gram29_checked : box12112_9_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram29_run (by decide +kernel)

def box12112_9_gram27 : Tree 12 := .split 0 0x0 2 3 (40356912213482) box12112_9_gram28 box12112_9_gram29
private theorem box12112_9_gram27_checked : box12112_9_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram27_run box12112_9_gram27_left_eq box12112_9_gram27_right_eq box12112_9_gram28_checked box12112_9_gram29_checked

def box12112_9_gram23 : Tree 12 := .split 1 0x8673 2 8 (-88640651402745) box12112_9_gram24 box12112_9_gram27
private theorem box12112_9_gram23_checked : box12112_9_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram23_run box12112_9_gram23_left_eq box12112_9_gram23_right_eq box12112_9_gram24_checked box12112_9_gram27_checked

private def box12112_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram22_right.bind (run row12112Orientation.signs 3 0x867365326130))).map Grid.toRows)
private def box12112_9_gram30_run0 : Option (Grid 12) := box12112_9_gram30_run0Rows.map Grid.ofRows
private theorem box12112_9_gram30_run0_eq : (box12112_9_gram22_right.bind (run row12112Orientation.signs 3 0x867365326130)) = box12112_9_gram30_run0 := by decide +kernel

private theorem box12112_9_gram30_run : box12112_9_gram22_right.bind (run row12112Orientation.signs 3 0x867365326130) = box12112_9_gram30_run0 :=
  box12112_9_gram30_run0_eq

private def box12112_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram30_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram30_left : Option (Grid 12) := box12112_9_gram30_leftRows.map Grid.ofRows
private theorem box12112_9_gram30_left_eq : splitChild? row12112Orientation.signs box12112_9_gram30_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram30_left := by decide +kernel

private def box12112_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram30_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram30_right : Option (Grid 12) := box12112_9_gram30_rightRows.map Grid.ofRows
private theorem box12112_9_gram30_right_eq : splitChild? row12112Orientation.signs box12112_9_gram30_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram30_right := by decide +kernel

private def box12112_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram30_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram31_run0 : Option (Grid 12) := box12112_9_gram31_run0Rows.map Grid.ofRows
private theorem box12112_9_gram31_run0_eq : (box12112_9_gram30_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram31_run0 := by decide +kernel

private theorem box12112_9_gram31_run : box12112_9_gram30_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram31_run0 :=
  box12112_9_gram31_run0_eq

private def box12112_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram31_run0 0 0 2 3 (40356912213482) false).map Grid.toRows)
private def box12112_9_gram31_left : Option (Grid 12) := box12112_9_gram31_leftRows.map Grid.ofRows
private theorem box12112_9_gram31_left_eq : splitChild? row12112Orientation.signs box12112_9_gram31_run0 0 0 2 3 (40356912213482) false = box12112_9_gram31_left := by decide +kernel

private def box12112_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram31_run0 0 0 2 3 (40356912213482) true).map Grid.toRows)
private def box12112_9_gram31_right : Option (Grid 12) := box12112_9_gram31_rightRows.map Grid.ofRows
private theorem box12112_9_gram31_right_eq : splitChild? row12112Orientation.signs box12112_9_gram31_run0 0 0 2 3 (40356912213482) true = box12112_9_gram31_right := by decide +kernel

private def box12112_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram31_left.bind (run row12112Orientation.signs 3 0x928772835382))).map Grid.toRows)
private def box12112_9_gram32_run0 : Option (Grid 12) := box12112_9_gram32_run0Rows.map Grid.ofRows
private theorem box12112_9_gram32_run0_eq : (box12112_9_gram31_left.bind (run row12112Orientation.signs 3 0x928772835382)) = box12112_9_gram32_run0 := by decide +kernel

private theorem box12112_9_gram32_run : box12112_9_gram31_left.bind (run row12112Orientation.signs 3 0x928772835382) = box12112_9_gram32_run0 :=
  box12112_9_gram32_run0_eq

private def box12112_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram32_run0 0 0 3 6 (-95251934540783) false).map Grid.toRows)
private def box12112_9_gram32_left : Option (Grid 12) := box12112_9_gram32_leftRows.map Grid.ofRows
private theorem box12112_9_gram32_left_eq : splitChild? row12112Orientation.signs box12112_9_gram32_run0 0 0 3 6 (-95251934540783) false = box12112_9_gram32_left := by decide +kernel

private def box12112_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram32_run0 0 0 3 6 (-95251934540783) true).map Grid.toRows)
private def box12112_9_gram32_right : Option (Grid 12) := box12112_9_gram32_rightRows.map Grid.ofRows
private theorem box12112_9_gram32_right_eq : splitChild? row12112Orientation.signs box12112_9_gram32_run0 0 0 3 6 (-95251934540783) true = box12112_9_gram32_right := by decide +kernel

private def box12112_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram32_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_9_gram33_run0 : Option (Grid 12) := box12112_9_gram33_run0Rows.map Grid.ofRows
private theorem box12112_9_gram33_run0_eq : (box12112_9_gram32_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_9_gram33_run0 := by decide +kernel

private theorem box12112_9_gram33_run : box12112_9_gram32_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_9_gram33_run0 :=
  box12112_9_gram33_run0_eq

def box12112_9_gram33 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_9_gram33_checked : box12112_9_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram33_run (by decide +kernel)

private def box12112_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram32_right.bind (run row12112Orientation.signs 12 0x829692868652659882969276928576839563936286326532))).map Grid.toRows)
private def box12112_9_gram34_run0 : Option (Grid 12) := box12112_9_gram34_run0Rows.map Grid.ofRows
private theorem box12112_9_gram34_run0_eq : (box12112_9_gram32_right.bind (run row12112Orientation.signs 12 0x829692868652659882969276928576839563936286326532)) = box12112_9_gram34_run0 := by decide +kernel

private theorem box12112_9_gram34_run : box12112_9_gram32_right.bind (run row12112Orientation.signs 12 0x829692868652659882969276928576839563936286326532) = box12112_9_gram34_run0 :=
  box12112_9_gram34_run0_eq

def box12112_9_gram34 : Tree 12 := .close 12 0x829692868652659882969276928576839563936286326532
private theorem box12112_9_gram34_checked : box12112_9_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram34_run (by decide +kernel)

def box12112_9_gram32 : Tree 12 := .split 3 0x928772835382 3 6 (-95251934540783) box12112_9_gram33 box12112_9_gram34
private theorem box12112_9_gram32_checked : box12112_9_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram32_run box12112_9_gram32_left_eq box12112_9_gram32_right_eq box12112_9_gram33_checked box12112_9_gram34_checked

private def box12112_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram31_right.bind (run row12112Orientation.signs 10 0x8296928595639562928393628632653292712130))).map Grid.toRows)
private def box12112_9_gram35_run0 : Option (Grid 12) := box12112_9_gram35_run0Rows.map Grid.ofRows
private theorem box12112_9_gram35_run0_eq : (box12112_9_gram31_right.bind (run row12112Orientation.signs 10 0x8296928595639562928393628632653292712130)) = box12112_9_gram35_run0 := by decide +kernel

private theorem box12112_9_gram35_run : box12112_9_gram31_right.bind (run row12112Orientation.signs 10 0x8296928595639562928393628632653292712130) = box12112_9_gram35_run0 :=
  box12112_9_gram35_run0_eq

def box12112_9_gram35 : Tree 12 := .close 10 0x8296928595639562928393628632653292712130
private theorem box12112_9_gram35_checked : box12112_9_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram35_run (by decide +kernel)

def box12112_9_gram31 : Tree 12 := .split 1 0x7283 2 3 (40356912213482) box12112_9_gram32 box12112_9_gram35
private theorem box12112_9_gram31_checked : box12112_9_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram31_run box12112_9_gram31_left_eq box12112_9_gram31_right_eq box12112_9_gram32_checked box12112_9_gram35_checked

private def box12112_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram30_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_9_gram36_run0 : Option (Grid 12) := box12112_9_gram36_run0Rows.map Grid.ofRows
private theorem box12112_9_gram36_run0_eq : (box12112_9_gram30_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_9_gram36_run0 := by decide +kernel

private theorem box12112_9_gram36_run : box12112_9_gram30_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_9_gram36_run0 :=
  box12112_9_gram36_run0_eq

private def box12112_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram36_run0 0 0 2 3 (40356912213482) false).map Grid.toRows)
private def box12112_9_gram36_left : Option (Grid 12) := box12112_9_gram36_leftRows.map Grid.ofRows
private theorem box12112_9_gram36_left_eq : splitChild? row12112Orientation.signs box12112_9_gram36_run0 0 0 2 3 (40356912213482) false = box12112_9_gram36_left := by decide +kernel

private def box12112_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram36_run0 0 0 2 3 (40356912213482) true).map Grid.toRows)
private def box12112_9_gram36_right : Option (Grid 12) := box12112_9_gram36_rightRows.map Grid.ofRows
private theorem box12112_9_gram36_right_eq : splitChild? row12112Orientation.signs box12112_9_gram36_run0 0 0 2 3 (40356912213482) true = box12112_9_gram36_right := by decide +kernel

private def box12112_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram36_left.bind (run row12112Orientation.signs 32 0x91766194918476b36482918284628452645242312180b387b873b8328132613243812180b387b873b8328132218081304298b387b296928381638153b9629362b8325132b2969283b8738073516393627032512092875086b376768372838632653261322130))).map Grid.toRows)
private def box12112_9_gram37_run0 : Option (Grid 12) := box12112_9_gram37_run0Rows.map Grid.ofRows
private theorem box12112_9_gram37_run0_eq : (box12112_9_gram36_left.bind (run row12112Orientation.signs 32 0x91766194918476b36482918284628452645242312180b387b873b8328132613243812180b387b873b8328132218081304298b387b296928381638153b9629362b8325132b2969283b8738073516393627032512092875086b376768372838632653261322130)) = box12112_9_gram37_run0 := by decide +kernel

private def box12112_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram37_run0.bind (run row12112Orientation.signs 19 0x91766194918476b36482918284628452645242312180b387b873b8328132613243812180b387))).map Grid.toRows)
private def box12112_9_gram37_run32 : Option (Grid 12) := box12112_9_gram37_run32Rows.map Grid.ofRows
private theorem box12112_9_gram37_run32_eq : (box12112_9_gram37_run0.bind (run row12112Orientation.signs 19 0x91766194918476b36482918284628452645242312180b387b873b8328132613243812180b387)) = box12112_9_gram37_run32 := by decide +kernel

private theorem box12112_9_gram37_run : box12112_9_gram36_left.bind (run row12112Orientation.signs 51 0x91766194918476b36482918284628452645242312180b387b873b8328132613243812180b387b873b8328132218081304298b387b296928381638153b9629362b8325132b2969283b8738073516393627032512092875086b376768372838632653261322130) = box12112_9_gram37_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x91766194918476b36482918284628452645242312180b387b873b8328132613243812180b387b873b8328132218081304298b387b296928381638153b9629362b8325132b2969283b8738073516393627032512092875086b376768372838632653261322130 box12112_9_gram37_run0_eq (box12112_9_gram37_run32_eq)

def box12112_9_gram37 : Tree 12 := .close 51 0x91766194918476b36482918284628452645242312180b387b873b8328132613243812180b387b873b8328132218081304298b387b296928381638153b9629362b8325132b2969283b8738073516393627032512092875086b376768372838632653261322130
private theorem box12112_9_gram37_checked : box12112_9_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram37_run (by decide +kernel)

private def box12112_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram36_right.bind (run row12112Orientation.signs 13 0x8462428184314321648043104210403143818632813260322130))).map Grid.toRows)
private def box12112_9_gram38_run0 : Option (Grid 12) := box12112_9_gram38_run0Rows.map Grid.ofRows
private theorem box12112_9_gram38_run0_eq : (box12112_9_gram36_right.bind (run row12112Orientation.signs 13 0x8462428184314321648043104210403143818632813260322130)) = box12112_9_gram38_run0 := by decide +kernel

private theorem box12112_9_gram38_run : box12112_9_gram36_right.bind (run row12112Orientation.signs 13 0x8462428184314321648043104210403143818632813260322130) = box12112_9_gram38_run0 :=
  box12112_9_gram38_run0_eq

def box12112_9_gram38 : Tree 12 := .close 13 0x8462428184314321648043104210403143818632813260322130
private theorem box12112_9_gram38_checked : box12112_9_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram38_run (by decide +kernel)

def box12112_9_gram36 : Tree 12 := .split 2 0x42858652 2 3 (40356912213482) box12112_9_gram37 box12112_9_gram38
private theorem box12112_9_gram36_checked : box12112_9_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram36_run box12112_9_gram36_left_eq box12112_9_gram36_right_eq box12112_9_gram37_checked box12112_9_gram38_checked

def box12112_9_gram30 : Tree 12 := .split 3 0x867365326130 2 8 (-88640651402745) box12112_9_gram31 box12112_9_gram36
private theorem box12112_9_gram30_checked : box12112_9_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram30_run box12112_9_gram30_left_eq box12112_9_gram30_right_eq box12112_9_gram31_checked box12112_9_gram36_checked

def box12112_9_gram22 : Tree 12 := .split 1 0x6032 3 6 (-107287414429341) box12112_9_gram23 box12112_9_gram30
private theorem box12112_9_gram22_checked : box12112_9_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram22_run box12112_9_gram22_left_eq box12112_9_gram22_right_eq box12112_9_gram23_checked box12112_9_gram30_checked

private def box12112_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram21_right.bind (run row12112Orientation.signs 8 0x21303260867372638632653260326320))).map Grid.toRows)
private def box12112_9_gram39_run0 : Option (Grid 12) := box12112_9_gram39_run0Rows.map Grid.ofRows
private theorem box12112_9_gram39_run0_eq : (box12112_9_gram21_right.bind (run row12112Orientation.signs 8 0x21303260867372638632653260326320)) = box12112_9_gram39_run0 := by decide +kernel

private theorem box12112_9_gram39_run : box12112_9_gram21_right.bind (run row12112Orientation.signs 8 0x21303260867372638632653260326320) = box12112_9_gram39_run0 :=
  box12112_9_gram39_run0_eq

private def box12112_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram39_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram39_left : Option (Grid 12) := box12112_9_gram39_leftRows.map Grid.ofRows
private theorem box12112_9_gram39_left_eq : splitChild? row12112Orientation.signs box12112_9_gram39_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram39_left := by decide +kernel

private def box12112_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram39_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram39_right : Option (Grid 12) := box12112_9_gram39_rightRows.map Grid.ofRows
private theorem box12112_9_gram39_right_eq : splitChild? row12112Orientation.signs box12112_9_gram39_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram39_right := by decide +kernel

private def box12112_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram39_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632))).map Grid.toRows)
private def box12112_9_gram40_run0 : Option (Grid 12) := box12112_9_gram40_run0Rows.map Grid.ofRows
private theorem box12112_9_gram40_run0_eq : (box12112_9_gram39_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632)) = box12112_9_gram40_run0 := by decide +kernel

private theorem box12112_9_gram40_run : box12112_9_gram39_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632) = box12112_9_gram40_run0 :=
  box12112_9_gram40_run0_eq

def box12112_9_gram40 : Tree 12 := .close 12 0x927692859563659295829562936292719286768372838632
private theorem box12112_9_gram40_checked : box12112_9_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram40_run (by decide +kernel)

private def box12112_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram39_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram41_run0 : Option (Grid 12) := box12112_9_gram41_run0Rows.map Grid.ofRows
private theorem box12112_9_gram41_run0_eq : (box12112_9_gram39_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram41_run0 := by decide +kernel

private theorem box12112_9_gram41_run : box12112_9_gram39_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram41_run0 :=
  box12112_9_gram41_run0_eq

private def box12112_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram41_run0 0 0 2 3 (81782897341239) false).map Grid.toRows)
private def box12112_9_gram41_left : Option (Grid 12) := box12112_9_gram41_leftRows.map Grid.ofRows
private theorem box12112_9_gram41_left_eq : splitChild? row12112Orientation.signs box12112_9_gram41_run0 0 0 2 3 (81782897341239) false = box12112_9_gram41_left := by decide +kernel

private def box12112_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram41_run0 0 0 2 3 (81782897341239) true).map Grid.toRows)
private def box12112_9_gram41_right : Option (Grid 12) := box12112_9_gram41_rightRows.map Grid.ofRows
private theorem box12112_9_gram41_right_eq : splitChild? row12112Orientation.signs box12112_9_gram41_run0 0 0 2 3 (81782897341239) true = box12112_9_gram41_right := by decide +kernel

private def box12112_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram41_left.bind (run row12112Orientation.signs 15 0x928692767683728386526598829695626532927172837183918281322130))).map Grid.toRows)
private def box12112_9_gram42_run0 : Option (Grid 12) := box12112_9_gram42_run0Rows.map Grid.ofRows
private theorem box12112_9_gram42_run0_eq : (box12112_9_gram41_left.bind (run row12112Orientation.signs 15 0x928692767683728386526598829695626532927172837183918281322130)) = box12112_9_gram42_run0 := by decide +kernel

private theorem box12112_9_gram42_run : box12112_9_gram41_left.bind (run row12112Orientation.signs 15 0x928692767683728386526598829695626532927172837183918281322130) = box12112_9_gram42_run0 :=
  box12112_9_gram42_run0_eq

def box12112_9_gram42 : Tree 12 := .close 15 0x928692767683728386526598829695626532927172837183918281322130
private theorem box12112_9_gram42_checked : box12112_9_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram42_run (by decide +kernel)

private def box12112_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram41_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130))).map Grid.toRows)
private def box12112_9_gram43_run0 : Option (Grid 12) := box12112_9_gram43_run0Rows.map Grid.ofRows
private theorem box12112_9_gram43_run0_eq : (box12112_9_gram41_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130)) = box12112_9_gram43_run0 := by decide +kernel

private theorem box12112_9_gram43_run : box12112_9_gram41_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130) = box12112_9_gram43_run0 :=
  box12112_9_gram43_run0_eq

def box12112_9_gram43 : Tree 12 := .close 10 0x9286927692857683728395628632653292712130
private theorem box12112_9_gram43_checked : box12112_9_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram43_run (by decide +kernel)

def box12112_9_gram41 : Tree 12 := .split 1 0x7283 2 3 (81782897341239) box12112_9_gram42 box12112_9_gram43
private theorem box12112_9_gram41_checked : box12112_9_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram41_run box12112_9_gram41_left_eq box12112_9_gram41_right_eq box12112_9_gram42_checked box12112_9_gram43_checked

def box12112_9_gram39 : Tree 12 := .split 8 0x21303260867372638632653260326320 2 8 (-88640651402745) box12112_9_gram40 box12112_9_gram41
private theorem box12112_9_gram39_checked : box12112_9_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram39_run box12112_9_gram39_left_eq box12112_9_gram39_right_eq box12112_9_gram40_checked box12112_9_gram41_checked

def box12112_9_gram21 : Tree 12 := .split 0 0x0 2 3 (62269819786480) box12112_9_gram22 box12112_9_gram39
private theorem box12112_9_gram21_checked : box12112_9_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram21_run box12112_9_gram21_left_eq box12112_9_gram21_right_eq box12112_9_gram22_checked box12112_9_gram39_checked

private def box12112_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram20_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_9_gram44_run0 : Option (Grid 12) := box12112_9_gram44_run0Rows.map Grid.ofRows
private theorem box12112_9_gram44_run0_eq : (box12112_9_gram20_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_9_gram44_run0 := by decide +kernel

private theorem box12112_9_gram44_run : box12112_9_gram20_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_9_gram44_run0 :=
  box12112_9_gram44_run0_eq

private def box12112_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram44_run0 0 0 2 3 (62269819786480) false).map Grid.toRows)
private def box12112_9_gram44_left : Option (Grid 12) := box12112_9_gram44_leftRows.map Grid.ofRows
private theorem box12112_9_gram44_left_eq : splitChild? row12112Orientation.signs box12112_9_gram44_run0 0 0 2 3 (62269819786480) false = box12112_9_gram44_left := by decide +kernel

private def box12112_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram44_run0 0 0 2 3 (62269819786480) true).map Grid.toRows)
private def box12112_9_gram44_right : Option (Grid 12) := box12112_9_gram44_rightRows.map Grid.ofRows
private theorem box12112_9_gram44_right_eq : splitChild? row12112Orientation.signs box12112_9_gram44_run0 0 0 2 3 (62269819786480) true = box12112_9_gram44_right := by decide +kernel

private def box12112_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram44_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram45_run0 : Option (Grid 12) := box12112_9_gram45_run0Rows.map Grid.ofRows
private theorem box12112_9_gram45_run0_eq : (box12112_9_gram44_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram45_run0 := by decide +kernel

private theorem box12112_9_gram45_run : box12112_9_gram44_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram45_run0 :=
  box12112_9_gram45_run0_eq

private def box12112_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram45_run0 0 0 3 6 (-107287414429341) false).map Grid.toRows)
private def box12112_9_gram45_left : Option (Grid 12) := box12112_9_gram45_leftRows.map Grid.ofRows
private theorem box12112_9_gram45_left_eq : splitChild? row12112Orientation.signs box12112_9_gram45_run0 0 0 3 6 (-107287414429341) false = box12112_9_gram45_left := by decide +kernel

private def box12112_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram45_run0 0 0 3 6 (-107287414429341) true).map Grid.toRows)
private def box12112_9_gram45_right : Option (Grid 12) := box12112_9_gram45_rightRows.map Grid.ofRows
private theorem box12112_9_gram45_right_eq : splitChild? row12112Orientation.signs box12112_9_gram45_run0 0 0 3 6 (-107287414429341) true = box12112_9_gram45_right := by decide +kernel

private theorem box12112_9_gram46_run : box12112_9_gram45_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram45_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram45_left

private def box12112_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram45_left 0 0 2 8 (-41842886894571) false).map Grid.toRows)
private def box12112_9_gram46_left : Option (Grid 12) := box12112_9_gram46_leftRows.map Grid.ofRows
private theorem box12112_9_gram46_left_eq : splitChild? row12112Orientation.signs box12112_9_gram45_left 0 0 2 8 (-41842886894571) false = box12112_9_gram46_left := by decide +kernel

private def box12112_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram45_left 0 0 2 8 (-41842886894571) true).map Grid.toRows)
private def box12112_9_gram46_right : Option (Grid 12) := box12112_9_gram46_rightRows.map Grid.ofRows
private theorem box12112_9_gram46_right_eq : splitChild? row12112Orientation.signs box12112_9_gram45_left 0 0 2 8 (-41842886894571) true = box12112_9_gram46_right := by decide +kernel

private theorem box12112_9_gram47_run : box12112_9_gram46_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram46_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram46_left

private def box12112_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram46_left 0 0 2 3 (40356912213482) false).map Grid.toRows)
private def box12112_9_gram47_left : Option (Grid 12) := box12112_9_gram47_leftRows.map Grid.ofRows
private theorem box12112_9_gram47_left_eq : splitChild? row12112Orientation.signs box12112_9_gram46_left 0 0 2 3 (40356912213482) false = box12112_9_gram47_left := by decide +kernel

private def box12112_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram46_left 0 0 2 3 (40356912213482) true).map Grid.toRows)
private def box12112_9_gram47_right : Option (Grid 12) := box12112_9_gram47_rightRows.map Grid.ofRows
private theorem box12112_9_gram47_right_eq : splitChild? row12112Orientation.signs box12112_9_gram46_left 0 0 2 3 (40356912213482) true = box12112_9_gram47_right := by decide +kernel

private def box12112_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram47_left.bind (run row12112Orientation.signs 11 0x84318421432142989283936292712180813272302130))).map Grid.toRows)
private def box12112_9_gram48_run0 : Option (Grid 12) := box12112_9_gram48_run0Rows.map Grid.ofRows
private theorem box12112_9_gram48_run0_eq : (box12112_9_gram47_left.bind (run row12112Orientation.signs 11 0x84318421432142989283936292712180813272302130)) = box12112_9_gram48_run0 := by decide +kernel

private theorem box12112_9_gram48_run : box12112_9_gram47_left.bind (run row12112Orientation.signs 11 0x84318421432142989283936292712180813272302130) = box12112_9_gram48_run0 :=
  box12112_9_gram48_run0_eq

def box12112_9_gram48 : Tree 12 := .close 11 0x84318421432142989283936292712180813272302130
private theorem box12112_9_gram48_checked : box12112_9_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram48_run (by decide +kernel)

private def box12112_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram47_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130))).map Grid.toRows)
private def box12112_9_gram49_run0 : Option (Grid 12) := box12112_9_gram49_run0Rows.map Grid.ofRows
private theorem box12112_9_gram49_run0_eq : (box12112_9_gram47_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130)) = box12112_9_gram49_run0 := by decide +kernel

private theorem box12112_9_gram49_run : box12112_9_gram47_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130) = box12112_9_gram49_run0 :=
  box12112_9_gram49_run0_eq

def box12112_9_gram49 : Tree 12 := .close 8 0x81949182842142109286863281322130
private theorem box12112_9_gram49_checked : box12112_9_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram49_run (by decide +kernel)

def box12112_9_gram47 : Tree 12 := .split 0 0x0 2 3 (40356912213482) box12112_9_gram48 box12112_9_gram49
private theorem box12112_9_gram47_checked : box12112_9_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram47_run box12112_9_gram47_left_eq box12112_9_gram47_right_eq box12112_9_gram48_checked box12112_9_gram49_checked

private def box12112_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram46_right.bind (run row12112Orientation.signs 13 0x8431842143212180429892838132213042859375758375825382))).map Grid.toRows)
private def box12112_9_gram50_run0 : Option (Grid 12) := box12112_9_gram50_run0Rows.map Grid.ofRows
private theorem box12112_9_gram50_run0_eq : (box12112_9_gram46_right.bind (run row12112Orientation.signs 13 0x8431842143212180429892838132213042859375758375825382)) = box12112_9_gram50_run0 := by decide +kernel

private theorem box12112_9_gram50_run : box12112_9_gram46_right.bind (run row12112Orientation.signs 13 0x8431842143212180429892838132213042859375758375825382) = box12112_9_gram50_run0 :=
  box12112_9_gram50_run0_eq

def box12112_9_gram50 : Tree 12 := .close 13 0x8431842143212180429892838132213042859375758375825382
private theorem box12112_9_gram50_checked : box12112_9_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram50_run (by decide +kernel)

def box12112_9_gram46 : Tree 12 := .split 0 0x0 2 8 (-41842886894571) box12112_9_gram47 box12112_9_gram50
private theorem box12112_9_gram46_checked : box12112_9_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram46_run box12112_9_gram46_left_eq box12112_9_gram46_right_eq box12112_9_gram47_checked box12112_9_gram50_checked

private def box12112_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram45_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_9_gram51_run0 : Option (Grid 12) := box12112_9_gram51_run0Rows.map Grid.ofRows
private theorem box12112_9_gram51_run0_eq : (box12112_9_gram45_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_9_gram51_run0 := by decide +kernel

private theorem box12112_9_gram51_run : box12112_9_gram45_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_9_gram51_run0 :=
  box12112_9_gram51_run0_eq

private def box12112_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram51_run0 0 0 2 8 (-41842886894571) false).map Grid.toRows)
private def box12112_9_gram51_left : Option (Grid 12) := box12112_9_gram51_leftRows.map Grid.ofRows
private theorem box12112_9_gram51_left_eq : splitChild? row12112Orientation.signs box12112_9_gram51_run0 0 0 2 8 (-41842886894571) false = box12112_9_gram51_left := by decide +kernel

private def box12112_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram51_run0 0 0 2 8 (-41842886894571) true).map Grid.toRows)
private def box12112_9_gram51_right : Option (Grid 12) := box12112_9_gram51_rightRows.map Grid.ofRows
private theorem box12112_9_gram51_right_eq : splitChild? row12112Orientation.signs box12112_9_gram51_run0 0 0 2 8 (-41842886894571) true = box12112_9_gram51_right := by decide +kernel

private def box12112_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram51_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_9_gram52_run0 : Option (Grid 12) := box12112_9_gram52_run0Rows.map Grid.ofRows
private theorem box12112_9_gram52_run0_eq : (box12112_9_gram51_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_9_gram52_run0 := by decide +kernel

private theorem box12112_9_gram52_run : box12112_9_gram51_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_9_gram52_run0 :=
  box12112_9_gram52_run0_eq

private def box12112_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram52_run0 0 0 2 3 (40356912213482) false).map Grid.toRows)
private def box12112_9_gram52_left : Option (Grid 12) := box12112_9_gram52_leftRows.map Grid.ofRows
private theorem box12112_9_gram52_left_eq : splitChild? row12112Orientation.signs box12112_9_gram52_run0 0 0 2 3 (40356912213482) false = box12112_9_gram52_left := by decide +kernel

private def box12112_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram52_run0 0 0 2 3 (40356912213482) true).map Grid.toRows)
private def box12112_9_gram52_right : Option (Grid 12) := box12112_9_gram52_rightRows.map Grid.ofRows
private theorem box12112_9_gram52_right_eq : splitChild? row12112Orientation.signs box12112_9_gram52_run0 0 0 2 3 (40356912213482) true = box12112_9_gram52_right := by decide +kernel

private def box12112_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram52_left.bind (run row12112Orientation.signs 13 0x4321439842989283938293628421218042989286863281322130))).map Grid.toRows)
private def box12112_9_gram53_run0 : Option (Grid 12) := box12112_9_gram53_run0Rows.map Grid.ofRows
private theorem box12112_9_gram53_run0_eq : (box12112_9_gram52_left.bind (run row12112Orientation.signs 13 0x4321439842989283938293628421218042989286863281322130)) = box12112_9_gram53_run0 := by decide +kernel

private theorem box12112_9_gram53_run : box12112_9_gram52_left.bind (run row12112Orientation.signs 13 0x4321439842989283938293628421218042989286863281322130) = box12112_9_gram53_run0 :=
  box12112_9_gram53_run0_eq

def box12112_9_gram53 : Tree 12 := .close 13 0x4321439842989283938293628421218042989286863281322130
private theorem box12112_9_gram53_checked : box12112_9_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram53_run (by decide +kernel)

private def box12112_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram52_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130))).map Grid.toRows)
private def box12112_9_gram54_run0 : Option (Grid 12) := box12112_9_gram54_run0Rows.map Grid.ofRows
private theorem box12112_9_gram54_run0_eq : (box12112_9_gram52_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130)) = box12112_9_gram54_run0 := by decide +kernel

private theorem box12112_9_gram54_run : box12112_9_gram52_right.bind (run row12112Orientation.signs 9 0x819484214298928391829362813292712130) = box12112_9_gram54_run0 :=
  box12112_9_gram54_run0_eq

def box12112_9_gram54 : Tree 12 := .close 9 0x819484214298928391829362813292712130
private theorem box12112_9_gram54_checked : box12112_9_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram54_run (by decide +kernel)

def box12112_9_gram52 : Tree 12 := .split 2 0x92868632 2 3 (40356912213482) box12112_9_gram53 box12112_9_gram54
private theorem box12112_9_gram52_checked : box12112_9_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram52_run box12112_9_gram52_left_eq box12112_9_gram52_right_eq box12112_9_gram53_checked box12112_9_gram54_checked

private def box12112_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram51_right.bind (run row12112Orientation.signs 13 0x8431842143212180429892838132213042859375758375825382))).map Grid.toRows)
private def box12112_9_gram55_run0 : Option (Grid 12) := box12112_9_gram55_run0Rows.map Grid.ofRows
private theorem box12112_9_gram55_run0_eq : (box12112_9_gram51_right.bind (run row12112Orientation.signs 13 0x8431842143212180429892838132213042859375758375825382)) = box12112_9_gram55_run0 := by decide +kernel

private theorem box12112_9_gram55_run : box12112_9_gram51_right.bind (run row12112Orientation.signs 13 0x8431842143212180429892838132213042859375758375825382) = box12112_9_gram55_run0 :=
  box12112_9_gram55_run0_eq

def box12112_9_gram55 : Tree 12 := .close 13 0x8431842143212180429892838132213042859375758375825382
private theorem box12112_9_gram55_checked : box12112_9_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram55_run (by decide +kernel)

def box12112_9_gram51 : Tree 12 := .split 2 0x86526532 2 8 (-41842886894571) box12112_9_gram52 box12112_9_gram55
private theorem box12112_9_gram51_checked : box12112_9_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram51_run box12112_9_gram51_left_eq box12112_9_gram51_right_eq box12112_9_gram52_checked box12112_9_gram55_checked

def box12112_9_gram45 : Tree 12 := .split 1 0x7283 3 6 (-107287414429341) box12112_9_gram46 box12112_9_gram51
private theorem box12112_9_gram45_checked : box12112_9_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram45_run box12112_9_gram45_left_eq box12112_9_gram45_right_eq box12112_9_gram46_checked box12112_9_gram51_checked

private def box12112_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram44_right.bind (run row12112Orientation.signs 12 0x204142314031432142854381842142108132326060322130))).map Grid.toRows)
private def box12112_9_gram56_run0 : Option (Grid 12) := box12112_9_gram56_run0Rows.map Grid.ofRows
private theorem box12112_9_gram56_run0_eq : (box12112_9_gram44_right.bind (run row12112Orientation.signs 12 0x204142314031432142854381842142108132326060322130)) = box12112_9_gram56_run0 := by decide +kernel

private theorem box12112_9_gram56_run : box12112_9_gram44_right.bind (run row12112Orientation.signs 12 0x204142314031432142854381842142108132326060322130) = box12112_9_gram56_run0 :=
  box12112_9_gram56_run0_eq

def box12112_9_gram56 : Tree 12 := .close 12 0x204142314031432142854381842142108132326060322130
private theorem box12112_9_gram56_checked : box12112_9_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram56_run (by decide +kernel)

def box12112_9_gram44 : Tree 12 := .split 1 0x4285 2 3 (62269819786480) box12112_9_gram45 box12112_9_gram56
private theorem box12112_9_gram44_checked : box12112_9_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram44_run box12112_9_gram44_left_eq box12112_9_gram44_right_eq box12112_9_gram45_checked box12112_9_gram56_checked

def box12112_9_gram20 : Tree 12 := .split 1 0x7263 2 8 (-65241769148658) box12112_9_gram21 box12112_9_gram44
private theorem box12112_9_gram20_checked : box12112_9_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram20_run box12112_9_gram20_left_eq box12112_9_gram20_right_eq box12112_9_gram21_checked box12112_9_gram44_checked

def box12112_9_gram18 : Tree 12 := .split 0 0x0 3 6 (-131358374206458) box12112_9_gram19 box12112_9_gram20
private theorem box12112_9_gram18_checked : box12112_9_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram18_run box12112_9_gram18_left_eq box12112_9_gram18_right_eq box12112_9_gram19_checked box12112_9_gram20_checked

def box12112_9_gram2 : Tree 12 := .split 5 0x3260213060323260b263 2 8 (-112039533656831) box12112_9_gram3 box12112_9_gram18
theorem box12112_9_gram2_checked : box12112_9_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram2_run box12112_9_gram2_left_eq box12112_9_gram2_right_eq box12112_9_gram3_checked box12112_9_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
