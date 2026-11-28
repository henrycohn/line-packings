module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032))).map Grid.toRows)
private def box12112_23_gram2_run0 : Option (Grid 12) := box12112_23_gram2_run0Rows.map Grid.ofRows
private theorem box12112_23_gram2_run0_eq : (box12112_23_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032)) = box12112_23_gram2_run0 := by decide +kernel

private theorem box12112_23_gram2_run : box12112_23_gram1_left.bind (run row12112Orientation.signs 4 0x3260603232606032) = box12112_23_gram2_run0 :=
  box12112_23_gram2_run0_eq

private def box12112_23_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram2_run0 0 0 2 8 (-113304701353747) false).map Grid.toRows)
private def box12112_23_gram2_left : Option (Grid 12) := box12112_23_gram2_leftRows.map Grid.ofRows
private theorem box12112_23_gram2_left_eq : splitChild? row12112Orientation.signs box12112_23_gram2_run0 0 0 2 8 (-113304701353747) false = box12112_23_gram2_left := by decide +kernel

private def box12112_23_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram2_run0 0 0 2 8 (-113304701353747) true).map Grid.toRows)
private def box12112_23_gram2_right : Option (Grid 12) := box12112_23_gram2_rightRows.map Grid.ofRows
private theorem box12112_23_gram2_right_eq : splitChild? row12112Orientation.signs box12112_23_gram2_run0 0 0 2 8 (-113304701353747) true = box12112_23_gram2_right := by decide +kernel

private def box12112_23_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram3_run0 : Option (Grid 12) := box12112_23_gram3_run0Rows.map Grid.ofRows
private theorem box12112_23_gram3_run0_eq : (box12112_23_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram3_run0 := by decide +kernel

private theorem box12112_23_gram3_run : box12112_23_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram3_run0 :=
  box12112_23_gram3_run0_eq

private def box12112_23_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram3_run0 0 0 3 6 (-123191823551349) false).map Grid.toRows)
private def box12112_23_gram3_left : Option (Grid 12) := box12112_23_gram3_leftRows.map Grid.ofRows
private theorem box12112_23_gram3_left_eq : splitChild? row12112Orientation.signs box12112_23_gram3_run0 0 0 3 6 (-123191823551349) false = box12112_23_gram3_left := by decide +kernel

private def box12112_23_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram3_run0 0 0 3 6 (-123191823551349) true).map Grid.toRows)
private def box12112_23_gram3_right : Option (Grid 12) := box12112_23_gram3_rightRows.map Grid.ofRows
private theorem box12112_23_gram3_right_eq : splitChild? row12112Orientation.signs box12112_23_gram3_run0 0 0 3 6 (-123191823551349) true = box12112_23_gram3_right := by decide +kernel

private def box12112_23_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632))).map Grid.toRows)
private def box12112_23_gram4_run0 : Option (Grid 12) := box12112_23_gram4_run0Rows.map Grid.ofRows
private theorem box12112_23_gram4_run0_eq : (box12112_23_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632)) = box12112_23_gram4_run0 := by decide +kernel

private theorem box12112_23_gram4_run : box12112_23_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632) = box12112_23_gram4_run0 :=
  box12112_23_gram4_run0_eq

def box12112_23_gram4 : Tree 12 := .close 9 0x976272989287928676838673827372638632
private theorem box12112_23_gram4_checked : box12112_23_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram4_run (by decide +kernel)

private def box12112_23_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_23_gram5_run0 : Option (Grid 12) := box12112_23_gram5_run0Rows.map Grid.ofRows
private theorem box12112_23_gram5_run0_eq : (box12112_23_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_23_gram5_run0 := by decide +kernel

private theorem box12112_23_gram5_run : box12112_23_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_23_gram5_run0 :=
  box12112_23_gram5_run0_eq

private def box12112_23_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram5_run0 0 0 2 3 (68602220963570) false).map Grid.toRows)
private def box12112_23_gram5_left : Option (Grid 12) := box12112_23_gram5_leftRows.map Grid.ofRows
private theorem box12112_23_gram5_left_eq : splitChild? row12112Orientation.signs box12112_23_gram5_run0 0 0 2 3 (68602220963570) false = box12112_23_gram5_left := by decide +kernel

private def box12112_23_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram5_run0 0 0 2 3 (68602220963570) true).map Grid.toRows)
private def box12112_23_gram5_right : Option (Grid 12) := box12112_23_gram5_rightRows.map Grid.ofRows
private theorem box12112_23_gram5_right_eq : splitChild? row12112Orientation.signs box12112_23_gram5_run0 0 0 2 3 (68602220963570) true = box12112_23_gram5_right := by decide +kernel

private def box12112_23_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram5_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram6_run0 : Option (Grid 12) := box12112_23_gram6_run0Rows.map Grid.ofRows
private theorem box12112_23_gram6_run0_eq : (box12112_23_gram5_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram6_run0 := by decide +kernel

private theorem box12112_23_gram6_run : box12112_23_gram5_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram6_run0 :=
  box12112_23_gram6_run0_eq

private def box12112_23_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram6_run0 0 0 2 8 (-147880177441804) false).map Grid.toRows)
private def box12112_23_gram6_left : Option (Grid 12) := box12112_23_gram6_leftRows.map Grid.ofRows
private theorem box12112_23_gram6_left_eq : splitChild? row12112Orientation.signs box12112_23_gram6_run0 0 0 2 8 (-147880177441804) false = box12112_23_gram6_left := by decide +kernel

private def box12112_23_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram6_run0 0 0 2 8 (-147880177441804) true).map Grid.toRows)
private def box12112_23_gram6_right : Option (Grid 12) := box12112_23_gram6_rightRows.map Grid.ofRows
private theorem box12112_23_gram6_right_eq : splitChild? row12112Orientation.signs box12112_23_gram6_run0 0 0 2 8 (-147880177441804) true = box12112_23_gram6_right := by decide +kernel

private def box12112_23_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram6_left.bind (run row12112Orientation.signs 9 0x639886739372637272989276768372838632))).map Grid.toRows)
private def box12112_23_gram7_run0 : Option (Grid 12) := box12112_23_gram7_run0Rows.map Grid.ofRows
private theorem box12112_23_gram7_run0_eq : (box12112_23_gram6_left.bind (run row12112Orientation.signs 9 0x639886739372637272989276768372838632)) = box12112_23_gram7_run0 := by decide +kernel

private theorem box12112_23_gram7_run : box12112_23_gram6_left.bind (run row12112Orientation.signs 9 0x639886739372637272989276768372838632) = box12112_23_gram7_run0 :=
  box12112_23_gram7_run0_eq

def box12112_23_gram7 : Tree 12 := .close 9 0x639886739372637272989276768372838632
private theorem box12112_23_gram7_checked : box12112_23_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram6_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram7_run (by decide +kernel)

private theorem box12112_23_gram8_run : box12112_23_gram6_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram6_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram6_right

private def box12112_23_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram6_right 0 0 3 6 (-99519470867560) false).map Grid.toRows)
private def box12112_23_gram8_left : Option (Grid 12) := box12112_23_gram8_leftRows.map Grid.ofRows
private theorem box12112_23_gram8_left_eq : splitChild? row12112Orientation.signs box12112_23_gram6_right 0 0 3 6 (-99519470867560) false = box12112_23_gram8_left := by decide +kernel

private def box12112_23_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram6_right 0 0 3 6 (-99519470867560) true).map Grid.toRows)
private def box12112_23_gram8_right : Option (Grid 12) := box12112_23_gram8_rightRows.map Grid.ofRows
private theorem box12112_23_gram8_right_eq : splitChild? row12112Orientation.signs box12112_23_gram6_right 0 0 3 6 (-99519470867560) true = box12112_23_gram8_right := by decide +kernel

private def box12112_23_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532))).map Grid.toRows)
private def box12112_23_gram9_run0 : Option (Grid 12) := box12112_23_gram9_run0Rows.map Grid.ofRows
private theorem box12112_23_gram9_run0_eq : (box12112_23_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532)) = box12112_23_gram9_run0 := by decide +kernel

private theorem box12112_23_gram9_run : box12112_23_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532) = box12112_23_gram9_run0 :=
  box12112_23_gram9_run0_eq

def box12112_23_gram9 : Tree 12 := .close 9 0x639893659582658293729286867386326532
private theorem box12112_23_gram9_checked : box12112_23_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram8_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram9_run (by decide +kernel)

private def box12112_23_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram8_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_23_gram10_run0 : Option (Grid 12) := box12112_23_gram10_run0Rows.map Grid.ofRows
private theorem box12112_23_gram10_run0_eq : (box12112_23_gram8_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_23_gram10_run0 := by decide +kernel

private theorem box12112_23_gram10_run : box12112_23_gram8_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_23_gram10_run0 :=
  box12112_23_gram10_run0_eq

private def box12112_23_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram10_run0 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram10_left : Option (Grid 12) := box12112_23_gram10_leftRows.map Grid.ofRows
private theorem box12112_23_gram10_left_eq : splitChild? row12112Orientation.signs box12112_23_gram10_run0 0 0 2 3 (47322022233016) false = box12112_23_gram10_left := by decide +kernel

private def box12112_23_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram10_run0 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram10_right : Option (Grid 12) := box12112_23_gram10_rightRows.map Grid.ofRows
private theorem box12112_23_gram10_right_eq : splitChild? row12112Orientation.signs box12112_23_gram10_run0 0 0 2 3 (47322022233016) true = box12112_23_gram10_right := by decide +kernel

private def box12112_23_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130))).map Grid.toRows)
private def box12112_23_gram11_run0 : Option (Grid 12) := box12112_23_gram11_run0Rows.map Grid.ofRows
private theorem box12112_23_gram11_run0_eq : (box12112_23_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130)) = box12112_23_gram11_run0 := by decide +kernel

private theorem box12112_23_gram11_run : box12112_23_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130) = box12112_23_gram11_run0 :=
  box12112_23_gram11_run0_eq

private def box12112_23_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram11_run0 0 0 2 8 (-130592439397776) false).map Grid.toRows)
private def box12112_23_gram11_left : Option (Grid 12) := box12112_23_gram11_leftRows.map Grid.ofRows
private theorem box12112_23_gram11_left_eq : splitChild? row12112Orientation.signs box12112_23_gram11_run0 0 0 2 8 (-130592439397776) false = box12112_23_gram11_left := by decide +kernel

private def box12112_23_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram11_run0 0 0 2 8 (-130592439397776) true).map Grid.toRows)
private def box12112_23_gram11_right : Option (Grid 12) := box12112_23_gram11_rightRows.map Grid.ofRows
private theorem box12112_23_gram11_right_eq : splitChild? row12112Orientation.signs box12112_23_gram11_run0 0 0 2 8 (-130592439397776) true = box12112_23_gram11_right := by decide +kernel

private def box12112_23_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram11_left.bind (run row12112Orientation.signs 16 0x3296639593659563926395826532927163987298927693659582928676838632))).map Grid.toRows)
private def box12112_23_gram12_run0 : Option (Grid 12) := box12112_23_gram12_run0Rows.map Grid.ofRows
private theorem box12112_23_gram12_run0_eq : (box12112_23_gram11_left.bind (run row12112Orientation.signs 16 0x3296639593659563926395826532927163987298927693659582928676838632)) = box12112_23_gram12_run0 := by decide +kernel

private theorem box12112_23_gram12_run : box12112_23_gram11_left.bind (run row12112Orientation.signs 16 0x3296639593659563926395826532927163987298927693659582928676838632) = box12112_23_gram12_run0 :=
  box12112_23_gram12_run0_eq

def box12112_23_gram12 : Tree 12 := .close 16 0x3296639593659563926395826532927163987298927693659582928676838632
private theorem box12112_23_gram12_checked : box12112_23_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram11_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram12_run (by decide +kernel)

private def box12112_23_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram11_right.bind (run row12112Orientation.signs 32 0x928595636582863263989365958286326532639892868632639886326398863263989365958286326398928693656582863263989365958293629286658253828632))).map Grid.toRows)
private def box12112_23_gram13_run0 : Option (Grid 12) := box12112_23_gram13_run0Rows.map Grid.ofRows
private theorem box12112_23_gram13_run0_eq : (box12112_23_gram11_right.bind (run row12112Orientation.signs 32 0x928595636582863263989365958286326532639892868632639886326398863263989365958286326398928693656582863263989365958293629286658253828632)) = box12112_23_gram13_run0 := by decide +kernel

private def box12112_23_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram13_run0.bind (run row12112Orientation.signs 1 0x9285))).map Grid.toRows)
private def box12112_23_gram13_run32 : Option (Grid 12) := box12112_23_gram13_run32Rows.map Grid.ofRows
private theorem box12112_23_gram13_run32_eq : (box12112_23_gram13_run0.bind (run row12112Orientation.signs 1 0x9285)) = box12112_23_gram13_run32 := by decide +kernel

private theorem box12112_23_gram13_run : box12112_23_gram11_right.bind (run row12112Orientation.signs 33 0x928595636582863263989365958286326532639892868632639886326398863263989365958286326398928693656582863263989365958293629286658253828632) = box12112_23_gram13_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x928595636582863263989365958286326532639892868632639886326398863263989365958286326398928693656582863263989365958293629286658253828632 box12112_23_gram13_run0_eq (box12112_23_gram13_run32_eq)

def box12112_23_gram13 : Tree 12 := .close 33 0x928595636582863263989365958286326532639892868632639886326398863263989365958286326398928693656582863263989365958293629286658253828632
private theorem box12112_23_gram13_checked : box12112_23_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram11_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram13_run (by decide +kernel)

def box12112_23_gram11 : Tree 12 := .split 4 0x9271728365322130 2 8 (-130592439397776) box12112_23_gram12 box12112_23_gram13
private theorem box12112_23_gram11_checked : box12112_23_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram10_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram11_run box12112_23_gram11_left_eq box12112_23_gram11_right_eq box12112_23_gram12_checked box12112_23_gram13_checked

private def box12112_23_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram10_right.bind (run row12112Orientation.signs 11 0x97627632927172969286768372837263863292712130))).map Grid.toRows)
private def box12112_23_gram14_run0 : Option (Grid 12) := box12112_23_gram14_run0Rows.map Grid.ofRows
private theorem box12112_23_gram14_run0_eq : (box12112_23_gram10_right.bind (run row12112Orientation.signs 11 0x97627632927172969286768372837263863292712130)) = box12112_23_gram14_run0 := by decide +kernel

private theorem box12112_23_gram14_run : box12112_23_gram10_right.bind (run row12112Orientation.signs 11 0x97627632927172969286768372837263863292712130) = box12112_23_gram14_run0 :=
  box12112_23_gram14_run0_eq

def box12112_23_gram14 : Tree 12 := .close 11 0x97627632927172969286768372837263863292712130
private theorem box12112_23_gram14_checked : box12112_23_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram10_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram14_run (by decide +kernel)

def box12112_23_gram10 : Tree 12 := .split 2 0x86737263 2 3 (47322022233016) box12112_23_gram11 box12112_23_gram14
private theorem box12112_23_gram10_checked : box12112_23_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram10_run box12112_23_gram10_left_eq box12112_23_gram10_right_eq box12112_23_gram11_checked box12112_23_gram14_checked

def box12112_23_gram8 : Tree 12 := .split 0 0x0 3 6 (-99519470867560) box12112_23_gram9 box12112_23_gram10
private theorem box12112_23_gram8_checked : box12112_23_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram6_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram8_run box12112_23_gram8_left_eq box12112_23_gram8_right_eq box12112_23_gram9_checked box12112_23_gram10_checked

def box12112_23_gram6 : Tree 12 := .split 1 0x7283 2 8 (-147880177441804) box12112_23_gram7 box12112_23_gram8
private theorem box12112_23_gram6_checked : box12112_23_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram5_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram6_run box12112_23_gram6_left_eq box12112_23_gram6_right_eq box12112_23_gram7_checked box12112_23_gram8_checked

private def box12112_23_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram5_right.bind (run row12112Orientation.signs 12 0x927692857683728382737263956286326532927121306320))).map Grid.toRows)
private def box12112_23_gram15_run0 : Option (Grid 12) := box12112_23_gram15_run0Rows.map Grid.ofRows
private theorem box12112_23_gram15_run0_eq : (box12112_23_gram5_right.bind (run row12112Orientation.signs 12 0x927692857683728382737263956286326532927121306320)) = box12112_23_gram15_run0 := by decide +kernel

private theorem box12112_23_gram15_run : box12112_23_gram5_right.bind (run row12112Orientation.signs 12 0x927692857683728382737263956286326532927121306320) = box12112_23_gram15_run0 :=
  box12112_23_gram15_run0_eq

def box12112_23_gram15 : Tree 12 := .close 12 0x927692857683728382737263956286326532927121306320
private theorem box12112_23_gram15_checked : box12112_23_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram5_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram15_run (by decide +kernel)

def box12112_23_gram5 : Tree 12 := .split 1 0x7263 2 3 (68602220963570) box12112_23_gram6 box12112_23_gram15
private theorem box12112_23_gram5_checked : box12112_23_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram5_run box12112_23_gram5_left_eq box12112_23_gram5_right_eq box12112_23_gram6_checked box12112_23_gram15_checked

def box12112_23_gram3 : Tree 12 := .split 1 0x7283 3 6 (-123191823551349) box12112_23_gram4 box12112_23_gram5
private theorem box12112_23_gram3_checked : box12112_23_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram3_run box12112_23_gram3_left_eq box12112_23_gram3_right_eq box12112_23_gram4_checked box12112_23_gram5_checked

private theorem box12112_23_gram16_run : box12112_23_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram2_right

private def box12112_23_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram2_right 0 0 3 6 (-123191823551349) false).map Grid.toRows)
private def box12112_23_gram16_left : Option (Grid 12) := box12112_23_gram16_leftRows.map Grid.ofRows
private theorem box12112_23_gram16_left_eq : splitChild? row12112Orientation.signs box12112_23_gram2_right 0 0 3 6 (-123191823551349) false = box12112_23_gram16_left := by decide +kernel

private def box12112_23_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram2_right 0 0 3 6 (-123191823551349) true).map Grid.toRows)
private def box12112_23_gram16_right : Option (Grid 12) := box12112_23_gram16_rightRows.map Grid.ofRows
private theorem box12112_23_gram16_right_eq : splitChild? row12112Orientation.signs box12112_23_gram2_right 0 0 3 6 (-123191823551349) true = box12112_23_gram16_right := by decide +kernel

private def box12112_23_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram16_left.bind (run row12112Orientation.signs 14 0xb3767683b562653232608630603232606032326086736173b2636032))).map Grid.toRows)
private def box12112_23_gram17_run0 : Option (Grid 12) := box12112_23_gram17_run0Rows.map Grid.ofRows
private theorem box12112_23_gram17_run0_eq : (box12112_23_gram16_left.bind (run row12112Orientation.signs 14 0xb3767683b562653232608630603232606032326086736173b2636032)) = box12112_23_gram17_run0 := by decide +kernel

private theorem box12112_23_gram17_run : box12112_23_gram16_left.bind (run row12112Orientation.signs 14 0xb3767683b562653232608630603232606032326086736173b2636032) = box12112_23_gram17_run0 :=
  box12112_23_gram17_run0_eq

private def box12112_23_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram17_run0 0 0 2 8 (-69673262428105) false).map Grid.toRows)
private def box12112_23_gram17_left : Option (Grid 12) := box12112_23_gram17_leftRows.map Grid.ofRows
private theorem box12112_23_gram17_left_eq : splitChild? row12112Orientation.signs box12112_23_gram17_run0 0 0 2 8 (-69673262428105) false = box12112_23_gram17_left := by decide +kernel

private def box12112_23_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram17_run0 0 0 2 8 (-69673262428105) true).map Grid.toRows)
private def box12112_23_gram17_right : Option (Grid 12) := box12112_23_gram17_rightRows.map Grid.ofRows
private theorem box12112_23_gram17_right_eq : splitChild? row12112Orientation.signs box12112_23_gram17_run0 0 0 2 8 (-69673262428105) true = box12112_23_gram17_right := by decide +kernel

private def box12112_23_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram17_left.bind (run row12112Orientation.signs 10 0x6398867393626398928686736398937676838632))).map Grid.toRows)
private def box12112_23_gram18_run0 : Option (Grid 12) := box12112_23_gram18_run0Rows.map Grid.ofRows
private theorem box12112_23_gram18_run0_eq : (box12112_23_gram17_left.bind (run row12112Orientation.signs 10 0x6398867393626398928686736398937676838632)) = box12112_23_gram18_run0 := by decide +kernel

private theorem box12112_23_gram18_run : box12112_23_gram17_left.bind (run row12112Orientation.signs 10 0x6398867393626398928686736398937676838632) = box12112_23_gram18_run0 :=
  box12112_23_gram18_run0_eq

def box12112_23_gram18 : Tree 12 := .close 10 0x6398867393626398928686736398937676838632
private theorem box12112_23_gram18_checked : box12112_23_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram17_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram18_run (by decide +kernel)

private def box12112_23_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram17_right.bind (run row12112Orientation.signs 32 0x639865b38652639865b386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b873867395826398b387b873867393626398b38792b6b985b8739582936292b6b98542859582b852))).map Grid.toRows)
private def box12112_23_gram19_run0 : Option (Grid 12) := box12112_23_gram19_run0Rows.map Grid.ofRows
private theorem box12112_23_gram19_run0_eq : (box12112_23_gram17_right.bind (run row12112Orientation.signs 32 0x639865b38652639865b386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b873867395826398b387b873867393626398b38792b6b985b8739582936292b6b98542859582b852)) = box12112_23_gram19_run0 := by decide +kernel

private def box12112_23_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram19_run0.bind (run row12112Orientation.signs 30 0x639865b38652639865b386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b873))).map Grid.toRows)
private def box12112_23_gram19_run32 : Option (Grid 12) := box12112_23_gram19_run32Rows.map Grid.ofRows
private theorem box12112_23_gram19_run32_eq : (box12112_23_gram19_run0.bind (run row12112Orientation.signs 30 0x639865b38652639865b386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b873)) = box12112_23_gram19_run32 := by decide +kernel

private theorem box12112_23_gram19_run : box12112_23_gram17_right.bind (run row12112Orientation.signs 62 0x639865b38652639865b386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b873867395826398b387b873867393626398b38792b6b985b8739582936292b6b98542859582b852) = box12112_23_gram19_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x639865b38652639865b386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b873867395826398b387b873867393626398b38792b6b985b8739582936292b6b98542859582b852 box12112_23_gram19_run0_eq (box12112_23_gram19_run32_eq)

private def box12112_23_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram19_run32 0 0 2 3 (51456926914591) false).map Grid.toRows)
private def box12112_23_gram19_left : Option (Grid 12) := box12112_23_gram19_leftRows.map Grid.ofRows
private theorem box12112_23_gram19_left_eq : splitChild? row12112Orientation.signs box12112_23_gram19_run32 0 0 2 3 (51456926914591) false = box12112_23_gram19_left := by decide +kernel

private def box12112_23_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram19_run32 0 0 2 3 (51456926914591) true).map Grid.toRows)
private def box12112_23_gram19_right : Option (Grid 12) := box12112_23_gram19_rightRows.map Grid.ofRows
private theorem box12112_23_gram19_right_eq : splitChild? row12112Orientation.signs box12112_23_gram19_run32 0 0 2 3 (51456926914591) true = box12112_23_gram19_right := by decide +kernel

private def box12112_23_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram19_left.bind (run row12112Orientation.signs 27 0x843184214321218043104210813240812180813080738163706384a2a8528652863061306398a2b565b3b56293628652653260322130))).map Grid.toRows)
private def box12112_23_gram20_run0 : Option (Grid 12) := box12112_23_gram20_run0Rows.map Grid.ofRows
private theorem box12112_23_gram20_run0_eq : (box12112_23_gram19_left.bind (run row12112Orientation.signs 27 0x843184214321218043104210813240812180813080738163706384a2a8528652863061306398a2b565b3b56293628652653260322130)) = box12112_23_gram20_run0 := by decide +kernel

private theorem box12112_23_gram20_run : box12112_23_gram19_left.bind (run row12112Orientation.signs 27 0x843184214321218043104210813240812180813080738163706384a2a8528652863061306398a2b565b3b56293628652653260322130) = box12112_23_gram20_run0 :=
  box12112_23_gram20_run0_eq

def box12112_23_gram20 : Tree 12 := .close 27 0x843184214321218043104210813240812180813080738163706384a2a8528652863061306398a2b565b3b56293628652653260322130
private theorem box12112_23_gram20_checked : box12112_23_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram19_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram20_run (by decide +kernel)

private def box12112_23_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram19_right.bind (run row12112Orientation.signs 2 0x20b5b263))).map Grid.toRows)
private def box12112_23_gram21_run0 : Option (Grid 12) := box12112_23_gram21_run0Rows.map Grid.ofRows
private theorem box12112_23_gram21_run0_eq : (box12112_23_gram19_right.bind (run row12112Orientation.signs 2 0x20b5b263)) = box12112_23_gram21_run0 := by decide +kernel

private theorem box12112_23_gram21_run : box12112_23_gram19_right.bind (run row12112Orientation.signs 2 0x20b5b263) = box12112_23_gram21_run0 :=
  box12112_23_gram21_run0_eq

def box12112_23_gram21 : Tree 12 := .close 2 0x20b5b263
private theorem box12112_23_gram21_checked : box12112_23_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram19_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram21_run (by decide +kernel)

def box12112_23_gram19 : Tree 12 := .split 62 0x639865b38652639865b386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b873867395826398b387b873867393626398b38792b6b985b8739582936292b6b98542859582b852 2 3 (51456926914591) box12112_23_gram20 box12112_23_gram21
private theorem box12112_23_gram19_checked : box12112_23_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram17_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram19_run box12112_23_gram19_left_eq box12112_23_gram19_right_eq box12112_23_gram20_checked box12112_23_gram21_checked

def box12112_23_gram17 : Tree 12 := .split 14 0xb3767683b562653232608630603232606032326086736173b2636032 2 8 (-69673262428105) box12112_23_gram18 box12112_23_gram19
private theorem box12112_23_gram17_checked : box12112_23_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram16_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram17_run box12112_23_gram17_left_eq box12112_23_gram17_right_eq box12112_23_gram18_checked box12112_23_gram19_checked

private def box12112_23_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram16_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_23_gram22_run0 : Option (Grid 12) := box12112_23_gram22_run0Rows.map Grid.ofRows
private theorem box12112_23_gram22_run0_eq : (box12112_23_gram16_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_23_gram22_run0 := by decide +kernel

private theorem box12112_23_gram22_run : box12112_23_gram16_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_23_gram22_run0 :=
  box12112_23_gram22_run0_eq

private def box12112_23_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram22_run0 0 0 2 8 (-69673262428105) false).map Grid.toRows)
private def box12112_23_gram22_left : Option (Grid 12) := box12112_23_gram22_leftRows.map Grid.ofRows
private theorem box12112_23_gram22_left_eq : splitChild? row12112Orientation.signs box12112_23_gram22_run0 0 0 2 8 (-69673262428105) false = box12112_23_gram22_left := by decide +kernel

private def box12112_23_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram22_run0 0 0 2 8 (-69673262428105) true).map Grid.toRows)
private def box12112_23_gram22_right : Option (Grid 12) := box12112_23_gram22_rightRows.map Grid.ofRows
private theorem box12112_23_gram22_right_eq : splitChild? row12112Orientation.signs box12112_23_gram22_run0 0 0 2 8 (-69673262428105) true = box12112_23_gram22_right := by decide +kernel

private theorem box12112_23_gram23_run : box12112_23_gram22_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram22_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram22_left

private def box12112_23_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram22_left 0 0 2 3 (68602220963570) false).map Grid.toRows)
private def box12112_23_gram23_left : Option (Grid 12) := box12112_23_gram23_leftRows.map Grid.ofRows
private theorem box12112_23_gram23_left_eq : splitChild? row12112Orientation.signs box12112_23_gram22_left 0 0 2 3 (68602220963570) false = box12112_23_gram23_left := by decide +kernel

private def box12112_23_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram22_left 0 0 2 3 (68602220963570) true).map Grid.toRows)
private def box12112_23_gram23_right : Option (Grid 12) := box12112_23_gram23_rightRows.map Grid.ofRows
private theorem box12112_23_gram23_right_eq : splitChild? row12112Orientation.signs box12112_23_gram22_left 0 0 2 3 (68602220963570) true = box12112_23_gram23_right := by decide +kernel

private theorem box12112_23_gram24_run : box12112_23_gram23_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram23_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram23_left

private def box12112_23_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram23_left 0 0 3 6 (-99519470867560) false).map Grid.toRows)
private def box12112_23_gram24_left : Option (Grid 12) := box12112_23_gram24_leftRows.map Grid.ofRows
private theorem box12112_23_gram24_left_eq : splitChild? row12112Orientation.signs box12112_23_gram23_left 0 0 3 6 (-99519470867560) false = box12112_23_gram24_left := by decide +kernel

private def box12112_23_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram23_left 0 0 3 6 (-99519470867560) true).map Grid.toRows)
private def box12112_23_gram24_right : Option (Grid 12) := box12112_23_gram24_rightRows.map Grid.ofRows
private theorem box12112_23_gram24_right_eq : splitChild? row12112Orientation.signs box12112_23_gram23_left 0 0 3 6 (-99519470867560) true = box12112_23_gram24_right := by decide +kernel

private def box12112_23_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram24_left.bind (run row12112Orientation.signs 4 0x92b686736173b263))).map Grid.toRows)
private def box12112_23_gram25_run0 : Option (Grid 12) := box12112_23_gram25_run0Rows.map Grid.ofRows
private theorem box12112_23_gram25_run0_eq : (box12112_23_gram24_left.bind (run row12112Orientation.signs 4 0x92b686736173b263)) = box12112_23_gram25_run0 := by decide +kernel

private theorem box12112_23_gram25_run : box12112_23_gram24_left.bind (run row12112Orientation.signs 4 0x92b686736173b263) = box12112_23_gram25_run0 :=
  box12112_23_gram25_run0_eq

private def box12112_23_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram25_run0 0 0 2 8 (-91488981890926) false).map Grid.toRows)
private def box12112_23_gram25_left : Option (Grid 12) := box12112_23_gram25_leftRows.map Grid.ofRows
private theorem box12112_23_gram25_left_eq : splitChild? row12112Orientation.signs box12112_23_gram25_run0 0 0 2 8 (-91488981890926) false = box12112_23_gram25_left := by decide +kernel

private def box12112_23_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram25_run0 0 0 2 8 (-91488981890926) true).map Grid.toRows)
private def box12112_23_gram25_right : Option (Grid 12) := box12112_23_gram25_rightRows.map Grid.ofRows
private theorem box12112_23_gram25_right_eq : splitChild? row12112Orientation.signs box12112_23_gram25_run0 0 0 2 8 (-91488981890926) true = box12112_23_gram25_right := by decide +kernel

private def box12112_23_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram25_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram26_run0 : Option (Grid 12) := box12112_23_gram26_run0Rows.map Grid.ofRows
private theorem box12112_23_gram26_run0_eq : (box12112_23_gram25_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram26_run0 := by decide +kernel

private theorem box12112_23_gram26_run : box12112_23_gram25_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram26_run0 :=
  box12112_23_gram26_run0_eq

private def box12112_23_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram26_run0 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram26_left : Option (Grid 12) := box12112_23_gram26_leftRows.map Grid.ofRows
private theorem box12112_23_gram26_left_eq : splitChild? row12112Orientation.signs box12112_23_gram26_run0 0 0 2 3 (47322022233016) false = box12112_23_gram26_left := by decide +kernel

private def box12112_23_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram26_run0 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram26_right : Option (Grid 12) := box12112_23_gram26_rightRows.map Grid.ofRows
private theorem box12112_23_gram26_right_eq : splitChild? row12112Orientation.signs box12112_23_gram26_run0 0 0 2 3 (47322022233016) true = box12112_23_gram26_right := by decide +kernel

private theorem box12112_23_gram27_run : box12112_23_gram26_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram26_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram26_left

private def box12112_23_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram26_left 0 0 3 6 (-111355647209455) false).map Grid.toRows)
private def box12112_23_gram27_left : Option (Grid 12) := box12112_23_gram27_leftRows.map Grid.ofRows
private theorem box12112_23_gram27_left_eq : splitChild? row12112Orientation.signs box12112_23_gram26_left 0 0 3 6 (-111355647209455) false = box12112_23_gram27_left := by decide +kernel

private def box12112_23_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram26_left 0 0 3 6 (-111355647209455) true).map Grid.toRows)
private def box12112_23_gram27_right : Option (Grid 12) := box12112_23_gram27_rightRows.map Grid.ofRows
private theorem box12112_23_gram27_right_eq : splitChild? row12112Orientation.signs box12112_23_gram26_left 0 0 3 6 (-111355647209455) true = box12112_23_gram27_right := by decide +kernel

private def box12112_23_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram27_left.bind (run row12112Orientation.signs 9 0x329892769365768395829362928686326532))).map Grid.toRows)
private def box12112_23_gram28_run0 : Option (Grid 12) := box12112_23_gram28_run0Rows.map Grid.ofRows
private theorem box12112_23_gram28_run0_eq : (box12112_23_gram27_left.bind (run row12112Orientation.signs 9 0x329892769365768395829362928686326532)) = box12112_23_gram28_run0 := by decide +kernel

private theorem box12112_23_gram28_run : box12112_23_gram27_left.bind (run row12112Orientation.signs 9 0x329892769365768395829362928686326532) = box12112_23_gram28_run0 :=
  box12112_23_gram28_run0_eq

def box12112_23_gram28 : Tree 12 := .close 9 0x329892769365768395829362928686326532
private theorem box12112_23_gram28_checked : box12112_23_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram27_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram28_run (by decide +kernel)

private def box12112_23_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram27_right.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532))).map Grid.toRows)
private def box12112_23_gram29_run0 : Option (Grid 12) := box12112_23_gram29_run0Rows.map Grid.ofRows
private theorem box12112_23_gram29_run0_eq : (box12112_23_gram27_right.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532)) = box12112_23_gram29_run0 := by decide +kernel

private theorem box12112_23_gram29_run : box12112_23_gram27_right.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532) = box12112_23_gram29_run0 :=
  box12112_23_gram29_run0_eq

def box12112_23_gram29 : Tree 12 := .close 7 0x6398936595829362928686326532
private theorem box12112_23_gram29_checked : box12112_23_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram27_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram29_run (by decide +kernel)

def box12112_23_gram27 : Tree 12 := .split 0 0x0 3 6 (-111355647209455) box12112_23_gram28 box12112_23_gram29
private theorem box12112_23_gram27_checked : box12112_23_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram27_run box12112_23_gram27_left_eq box12112_23_gram27_right_eq box12112_23_gram28_checked box12112_23_gram29_checked

private def box12112_23_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram26_right.bind (run row12112Orientation.signs 14 0x95636592958295629362927163989286728393628632653292712130))).map Grid.toRows)
private def box12112_23_gram30_run0 : Option (Grid 12) := box12112_23_gram30_run0Rows.map Grid.ofRows
private theorem box12112_23_gram30_run0_eq : (box12112_23_gram26_right.bind (run row12112Orientation.signs 14 0x95636592958295629362927163989286728393628632653292712130)) = box12112_23_gram30_run0 := by decide +kernel

private theorem box12112_23_gram30_run : box12112_23_gram26_right.bind (run row12112Orientation.signs 14 0x95636592958295629362927163989286728393628632653292712130) = box12112_23_gram30_run0 :=
  box12112_23_gram30_run0_eq

def box12112_23_gram30 : Tree 12 := .close 14 0x95636592958295629362927163989286728393628632653292712130
private theorem box12112_23_gram30_checked : box12112_23_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram26_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram30_run (by decide +kernel)

def box12112_23_gram26 : Tree 12 := .split 1 0x7283 2 3 (47322022233016) box12112_23_gram27 box12112_23_gram30
private theorem box12112_23_gram26_checked : box12112_23_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram26_run box12112_23_gram26_left_eq box12112_23_gram26_right_eq box12112_23_gram27_checked box12112_23_gram30_checked

private def box12112_23_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram25_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_23_gram31_run0 : Option (Grid 12) := box12112_23_gram31_run0Rows.map Grid.ofRows
private theorem box12112_23_gram31_run0_eq : (box12112_23_gram25_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram31_run0 := by decide +kernel

private theorem box12112_23_gram31_run : box12112_23_gram25_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram31_run0 :=
  box12112_23_gram31_run0_eq

private def box12112_23_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram31_run0 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram31_left : Option (Grid 12) := box12112_23_gram31_leftRows.map Grid.ofRows
private theorem box12112_23_gram31_left_eq : splitChild? row12112Orientation.signs box12112_23_gram31_run0 0 0 2 3 (47322022233016) false = box12112_23_gram31_left := by decide +kernel

private def box12112_23_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram31_run0 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram31_right : Option (Grid 12) := box12112_23_gram31_rightRows.map Grid.ofRows
private theorem box12112_23_gram31_right_eq : splitChild? row12112Orientation.signs box12112_23_gram31_run0 0 0 2 3 (47322022233016) true = box12112_23_gram31_right := by decide +kernel

private def box12112_23_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram31_left.bind (run row12112Orientation.signs 24 0x439693846483846364824382843242818431423143104210403143104381403181324381218081328163863261322130))).map Grid.toRows)
private def box12112_23_gram32_run0 : Option (Grid 12) := box12112_23_gram32_run0Rows.map Grid.ofRows
private theorem box12112_23_gram32_run0_eq : (box12112_23_gram31_left.bind (run row12112Orientation.signs 24 0x439693846483846364824382843242818431423143104210403143104381403181324381218081328163863261322130)) = box12112_23_gram32_run0 := by decide +kernel

private theorem box12112_23_gram32_run : box12112_23_gram31_left.bind (run row12112Orientation.signs 24 0x439693846483846364824382843242818431423143104210403143104381403181324381218081328163863261322130) = box12112_23_gram32_run0 :=
  box12112_23_gram32_run0_eq

def box12112_23_gram32 : Tree 12 := .close 24 0x439693846483846364824382843242818431423143104210403143104381403181324381218081328163863261322130
private theorem box12112_23_gram32_checked : box12112_23_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram31_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram32_run (by decide +kernel)

private def box12112_23_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram31_right.bind (run row12112Orientation.signs 17 0x92869276768392837283863263988296928393629271928672839182863281322130))).map Grid.toRows)
private def box12112_23_gram33_run0 : Option (Grid 12) := box12112_23_gram33_run0Rows.map Grid.ofRows
private theorem box12112_23_gram33_run0_eq : (box12112_23_gram31_right.bind (run row12112Orientation.signs 17 0x92869276768392837283863263988296928393629271928672839182863281322130)) = box12112_23_gram33_run0 := by decide +kernel

private theorem box12112_23_gram33_run : box12112_23_gram31_right.bind (run row12112Orientation.signs 17 0x92869276768392837283863263988296928393629271928672839182863281322130) = box12112_23_gram33_run0 :=
  box12112_23_gram33_run0_eq

def box12112_23_gram33 : Tree 12 := .close 17 0x92869276768392837283863263988296928393629271928672839182863281322130
private theorem box12112_23_gram33_checked : box12112_23_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram31_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram33_run (by decide +kernel)

def box12112_23_gram31 : Tree 12 := .split 1 0x4285 2 3 (47322022233016) box12112_23_gram32 box12112_23_gram33
private theorem box12112_23_gram31_checked : box12112_23_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram31_run box12112_23_gram31_left_eq box12112_23_gram31_right_eq box12112_23_gram32_checked box12112_23_gram33_checked

def box12112_23_gram25 : Tree 12 := .split 4 0x92b686736173b263 2 8 (-91488981890926) box12112_23_gram26 box12112_23_gram31
private theorem box12112_23_gram25_checked : box12112_23_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram25_run box12112_23_gram25_left_eq box12112_23_gram25_right_eq box12112_23_gram26_checked box12112_23_gram31_checked

private def box12112_23_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram24_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_23_gram34_run0 : Option (Grid 12) := box12112_23_gram34_run0Rows.map Grid.ofRows
private theorem box12112_23_gram34_run0_eq : (box12112_23_gram24_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_23_gram34_run0 := by decide +kernel

private theorem box12112_23_gram34_run : box12112_23_gram24_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_23_gram34_run0 :=
  box12112_23_gram34_run0_eq

private def box12112_23_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram34_run0 0 0 2 8 (-91488981890926) false).map Grid.toRows)
private def box12112_23_gram34_left : Option (Grid 12) := box12112_23_gram34_leftRows.map Grid.ofRows
private theorem box12112_23_gram34_left_eq : splitChild? row12112Orientation.signs box12112_23_gram34_run0 0 0 2 8 (-91488981890926) false = box12112_23_gram34_left := by decide +kernel

private def box12112_23_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram34_run0 0 0 2 8 (-91488981890926) true).map Grid.toRows)
private def box12112_23_gram34_right : Option (Grid 12) := box12112_23_gram34_rightRows.map Grid.ofRows
private theorem box12112_23_gram34_right_eq : splitChild? row12112Orientation.signs box12112_23_gram34_run0 0 0 2 8 (-91488981890926) true = box12112_23_gram34_right := by decide +kernel

private theorem box12112_23_gram35_run : box12112_23_gram34_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram34_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram34_left

private def box12112_23_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram34_left 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram35_left : Option (Grid 12) := box12112_23_gram35_leftRows.map Grid.ofRows
private theorem box12112_23_gram35_left_eq : splitChild? row12112Orientation.signs box12112_23_gram34_left 0 0 2 3 (47322022233016) false = box12112_23_gram35_left := by decide +kernel

private def box12112_23_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram34_left 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram35_right : Option (Grid 12) := box12112_23_gram35_rightRows.map Grid.ofRows
private theorem box12112_23_gram35_right_eq : splitChild? row12112Orientation.signs box12112_23_gram34_left 0 0 2 3 (47322022233016) true = box12112_23_gram35_right := by decide +kernel

private def box12112_23_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram35_left.bind (run row12112Orientation.signs 3 0x928772835382))).map Grid.toRows)
private def box12112_23_gram36_run0 : Option (Grid 12) := box12112_23_gram36_run0Rows.map Grid.ofRows
private theorem box12112_23_gram36_run0_eq : (box12112_23_gram35_left.bind (run row12112Orientation.signs 3 0x928772835382)) = box12112_23_gram36_run0 := by decide +kernel

private theorem box12112_23_gram36_run : box12112_23_gram35_left.bind (run row12112Orientation.signs 3 0x928772835382) = box12112_23_gram36_run0 :=
  box12112_23_gram36_run0_eq

private def box12112_23_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram36_run0 0 0 3 6 (-87683294525665) false).map Grid.toRows)
private def box12112_23_gram36_left : Option (Grid 12) := box12112_23_gram36_leftRows.map Grid.ofRows
private theorem box12112_23_gram36_left_eq : splitChild? row12112Orientation.signs box12112_23_gram36_run0 0 0 3 6 (-87683294525665) false = box12112_23_gram36_left := by decide +kernel

private def box12112_23_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram36_run0 0 0 3 6 (-87683294525665) true).map Grid.toRows)
private def box12112_23_gram36_right : Option (Grid 12) := box12112_23_gram36_rightRows.map Grid.ofRows
private theorem box12112_23_gram36_right_eq : splitChild? row12112Orientation.signs box12112_23_gram36_run0 0 0 3 6 (-87683294525665) true = box12112_23_gram36_right := by decide +kernel

private def box12112_23_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram36_left.bind (run row12112Orientation.signs 11 0x82969285956365326398936595829362928686326532))).map Grid.toRows)
private def box12112_23_gram37_run0 : Option (Grid 12) := box12112_23_gram37_run0Rows.map Grid.ofRows
private theorem box12112_23_gram37_run0_eq : (box12112_23_gram36_left.bind (run row12112Orientation.signs 11 0x82969285956365326398936595829362928686326532)) = box12112_23_gram37_run0 := by decide +kernel

private theorem box12112_23_gram37_run : box12112_23_gram36_left.bind (run row12112Orientation.signs 11 0x82969285956365326398936595829362928686326532) = box12112_23_gram37_run0 :=
  box12112_23_gram37_run0_eq

def box12112_23_gram37 : Tree 12 := .close 11 0x82969285956365326398936595829362928686326532
private theorem box12112_23_gram37_checked : box12112_23_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram36_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram37_run (by decide +kernel)

private theorem box12112_23_gram38_run : box12112_23_gram36_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram36_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram36_right

private def box12112_23_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram36_right 0 0 2 8 (-102396841622337) false).map Grid.toRows)
private def box12112_23_gram38_left : Option (Grid 12) := box12112_23_gram38_leftRows.map Grid.ofRows
private theorem box12112_23_gram38_left_eq : splitChild? row12112Orientation.signs box12112_23_gram36_right 0 0 2 8 (-102396841622337) false = box12112_23_gram38_left := by decide +kernel

private def box12112_23_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram36_right 0 0 2 8 (-102396841622337) true).map Grid.toRows)
private def box12112_23_gram38_right : Option (Grid 12) := box12112_23_gram38_rightRows.map Grid.ofRows
private theorem box12112_23_gram38_right_eq : splitChild? row12112Orientation.signs box12112_23_gram36_right 0 0 2 8 (-102396841622337) true = box12112_23_gram38_right := by decide +kernel

private def box12112_23_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram38_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632))).map Grid.toRows)
private def box12112_23_gram39_run0 : Option (Grid 12) := box12112_23_gram39_run0Rows.map Grid.ofRows
private theorem box12112_23_gram39_run0_eq : (box12112_23_gram38_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632)) = box12112_23_gram39_run0 := by decide +kernel

private theorem box12112_23_gram39_run : box12112_23_gram38_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632) = box12112_23_gram39_run0 :=
  box12112_23_gram39_run0_eq

def box12112_23_gram39 : Tree 12 := .close 7 0x8296928692859563658253828632
private theorem box12112_23_gram39_checked : box12112_23_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram38_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram39_run (by decide +kernel)

private def box12112_23_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram38_right.bind (run row12112Orientation.signs 10 0x8296928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_23_gram40_run0 : Option (Grid 12) := box12112_23_gram40_run0Rows.map Grid.ofRows
private theorem box12112_23_gram40_run0_eq : (box12112_23_gram38_right.bind (run row12112Orientation.signs 10 0x8296928692769285768372839563658253828632)) = box12112_23_gram40_run0 := by decide +kernel

private theorem box12112_23_gram40_run : box12112_23_gram38_right.bind (run row12112Orientation.signs 10 0x8296928692769285768372839563658253828632) = box12112_23_gram40_run0 :=
  box12112_23_gram40_run0_eq

def box12112_23_gram40 : Tree 12 := .close 10 0x8296928692769285768372839563658253828632
private theorem box12112_23_gram40_checked : box12112_23_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram38_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram40_run (by decide +kernel)

def box12112_23_gram38 : Tree 12 := .split 0 0x0 2 8 (-102396841622337) box12112_23_gram39 box12112_23_gram40
private theorem box12112_23_gram38_checked : box12112_23_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram38_run box12112_23_gram38_left_eq box12112_23_gram38_right_eq box12112_23_gram39_checked box12112_23_gram40_checked

def box12112_23_gram36 : Tree 12 := .split 3 0x928772835382 3 6 (-87683294525665) box12112_23_gram37 box12112_23_gram38
private theorem box12112_23_gram36_checked : box12112_23_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram35_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram36_run box12112_23_gram36_left_eq box12112_23_gram36_right_eq box12112_23_gram37_checked box12112_23_gram38_checked

private def box12112_23_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram35_right.bind (run row12112Orientation.signs 13 0x9271918281328163817371326130928672835382863260322130))).map Grid.toRows)
private def box12112_23_gram41_run0 : Option (Grid 12) := box12112_23_gram41_run0Rows.map Grid.ofRows
private theorem box12112_23_gram41_run0_eq : (box12112_23_gram35_right.bind (run row12112Orientation.signs 13 0x9271918281328163817371326130928672835382863260322130)) = box12112_23_gram41_run0 := by decide +kernel

private theorem box12112_23_gram41_run : box12112_23_gram35_right.bind (run row12112Orientation.signs 13 0x9271918281328163817371326130928672835382863260322130) = box12112_23_gram41_run0 :=
  box12112_23_gram41_run0_eq

private def box12112_23_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram41_run0 0 0 3 6 (-87683294525665) false).map Grid.toRows)
private def box12112_23_gram41_left : Option (Grid 12) := box12112_23_gram41_leftRows.map Grid.ofRows
private theorem box12112_23_gram41_left_eq : splitChild? row12112Orientation.signs box12112_23_gram41_run0 0 0 3 6 (-87683294525665) false = box12112_23_gram41_left := by decide +kernel

private def box12112_23_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram41_run0 0 0 3 6 (-87683294525665) true).map Grid.toRows)
private def box12112_23_gram41_right : Option (Grid 12) := box12112_23_gram41_rightRows.map Grid.ofRows
private theorem box12112_23_gram41_right_eq : splitChild? row12112Orientation.signs box12112_23_gram41_run0 0 0 3 6 (-87683294525665) true = box12112_23_gram41_right := by decide +kernel

private def box12112_23_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram41_left.bind (run row12112Orientation.signs 14 0x82656593867395639582936265326398928686739562936286326532))).map Grid.toRows)
private def box12112_23_gram42_run0 : Option (Grid 12) := box12112_23_gram42_run0Rows.map Grid.ofRows
private theorem box12112_23_gram42_run0_eq : (box12112_23_gram41_left.bind (run row12112Orientation.signs 14 0x82656593867395639582936265326398928686739562936286326532)) = box12112_23_gram42_run0 := by decide +kernel

private theorem box12112_23_gram42_run : box12112_23_gram41_left.bind (run row12112Orientation.signs 14 0x82656593867395639582936265326398928686739562936286326532) = box12112_23_gram42_run0 :=
  box12112_23_gram42_run0_eq

def box12112_23_gram42 : Tree 12 := .close 14 0x82656593867395639582936265326398928686739562936286326532
private theorem box12112_23_gram42_checked : box12112_23_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram41_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram42_run (by decide +kernel)

private def box12112_23_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram41_right.bind (run row12112Orientation.signs 5 0x95629362928686326532))).map Grid.toRows)
private def box12112_23_gram43_run0 : Option (Grid 12) := box12112_23_gram43_run0Rows.map Grid.ofRows
private theorem box12112_23_gram43_run0_eq : (box12112_23_gram41_right.bind (run row12112Orientation.signs 5 0x95629362928686326532)) = box12112_23_gram43_run0 := by decide +kernel

private theorem box12112_23_gram43_run : box12112_23_gram41_right.bind (run row12112Orientation.signs 5 0x95629362928686326532) = box12112_23_gram43_run0 :=
  box12112_23_gram43_run0_eq

private def box12112_23_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram43_run0 0 0 2 8 (-102396841622337) false).map Grid.toRows)
private def box12112_23_gram43_left : Option (Grid 12) := box12112_23_gram43_leftRows.map Grid.ofRows
private theorem box12112_23_gram43_left_eq : splitChild? row12112Orientation.signs box12112_23_gram43_run0 0 0 2 8 (-102396841622337) false = box12112_23_gram43_left := by decide +kernel

private def box12112_23_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram43_run0 0 0 2 8 (-102396841622337) true).map Grid.toRows)
private def box12112_23_gram43_right : Option (Grid 12) := box12112_23_gram43_rightRows.map Grid.ofRows
private theorem box12112_23_gram43_right_eq : splitChild? row12112Orientation.signs box12112_23_gram43_run0 0 0 2 8 (-102396841622337) true = box12112_23_gram43_right := by decide +kernel

private def box12112_23_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram43_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_23_gram44_run0 : Option (Grid 12) := box12112_23_gram44_run0Rows.map Grid.ofRows
private theorem box12112_23_gram44_run0_eq : (box12112_23_gram43_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_23_gram44_run0 := by decide +kernel

private theorem box12112_23_gram44_run : box12112_23_gram43_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_23_gram44_run0 :=
  box12112_23_gram44_run0_eq

def box12112_23_gram44 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_23_gram44_checked : box12112_23_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram43_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram44_run (by decide +kernel)

private def box12112_23_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram43_right.bind (run row12112Orientation.signs 8 0x92868695928595639582658293825382))).map Grid.toRows)
private def box12112_23_gram45_run0 : Option (Grid 12) := box12112_23_gram45_run0Rows.map Grid.ofRows
private theorem box12112_23_gram45_run0_eq : (box12112_23_gram43_right.bind (run row12112Orientation.signs 8 0x92868695928595639582658293825382)) = box12112_23_gram45_run0 := by decide +kernel

private theorem box12112_23_gram45_run : box12112_23_gram43_right.bind (run row12112Orientation.signs 8 0x92868695928595639582658293825382) = box12112_23_gram45_run0 :=
  box12112_23_gram45_run0_eq

def box12112_23_gram45 : Tree 12 := .close 8 0x92868695928595639582658293825382
private theorem box12112_23_gram45_checked : box12112_23_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram43_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram45_run (by decide +kernel)

def box12112_23_gram43 : Tree 12 := .split 5 0x95629362928686326532 2 8 (-102396841622337) box12112_23_gram44 box12112_23_gram45
private theorem box12112_23_gram43_checked : box12112_23_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram41_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram43_run box12112_23_gram43_left_eq box12112_23_gram43_right_eq box12112_23_gram44_checked box12112_23_gram45_checked

def box12112_23_gram41 : Tree 12 := .split 13 0x9271918281328163817371326130928672835382863260322130 3 6 (-87683294525665) box12112_23_gram42 box12112_23_gram43
private theorem box12112_23_gram41_checked : box12112_23_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram35_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram41_run box12112_23_gram41_left_eq box12112_23_gram41_right_eq box12112_23_gram42_checked box12112_23_gram43_checked

def box12112_23_gram35 : Tree 12 := .split 0 0x0 2 3 (47322022233016) box12112_23_gram36 box12112_23_gram41
private theorem box12112_23_gram35_checked : box12112_23_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram34_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram35_run box12112_23_gram35_left_eq box12112_23_gram35_right_eq box12112_23_gram36_checked box12112_23_gram41_checked

private def box12112_23_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram34_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_23_gram46_run0 : Option (Grid 12) := box12112_23_gram46_run0Rows.map Grid.ofRows
private theorem box12112_23_gram46_run0_eq : (box12112_23_gram34_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram46_run0 := by decide +kernel

private theorem box12112_23_gram46_run : box12112_23_gram34_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram46_run0 :=
  box12112_23_gram46_run0_eq

private def box12112_23_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram46_run0 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram46_left : Option (Grid 12) := box12112_23_gram46_leftRows.map Grid.ofRows
private theorem box12112_23_gram46_left_eq : splitChild? row12112Orientation.signs box12112_23_gram46_run0 0 0 2 3 (47322022233016) false = box12112_23_gram46_left := by decide +kernel

private def box12112_23_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram46_run0 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram46_right : Option (Grid 12) := box12112_23_gram46_rightRows.map Grid.ofRows
private theorem box12112_23_gram46_right_eq : splitChild? row12112Orientation.signs box12112_23_gram46_run0 0 0 2 3 (47322022233016) true = box12112_23_gram46_right := by decide +kernel

private def box12112_23_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram46_left.bind (run row12112Orientation.signs 32 0x826464834283846342638643648284324281843142314310421040314310438140318132438121808132816381535132516361326130512050628632653260322130))).map Grid.toRows)
private def box12112_23_gram47_run0 : Option (Grid 12) := box12112_23_gram47_run0Rows.map Grid.ofRows
private theorem box12112_23_gram47_run0_eq : (box12112_23_gram46_left.bind (run row12112Orientation.signs 32 0x826464834283846342638643648284324281843142314310421040314310438140318132438121808132816381535132516361326130512050628632653260322130)) = box12112_23_gram47_run0 := by decide +kernel

private def box12112_23_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram47_run0.bind (run row12112Orientation.signs 1 0x8264))).map Grid.toRows)
private def box12112_23_gram47_run32 : Option (Grid 12) := box12112_23_gram47_run32Rows.map Grid.ofRows
private theorem box12112_23_gram47_run32_eq : (box12112_23_gram47_run0.bind (run row12112Orientation.signs 1 0x8264)) = box12112_23_gram47_run32 := by decide +kernel

private theorem box12112_23_gram47_run : box12112_23_gram46_left.bind (run row12112Orientation.signs 33 0x826464834283846342638643648284324281843142314310421040314310438140318132438121808132816381535132516361326130512050628632653260322130) = box12112_23_gram47_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x826464834283846342638643648284324281843142314310421040314310438140318132438121808132816381535132516361326130512050628632653260322130 box12112_23_gram47_run0_eq (box12112_23_gram47_run32_eq)

def box12112_23_gram47 : Tree 12 := .close 33 0x826464834283846342638643648284324281843142314310421040314310438140318132438121808132816381535132516361326130512050628632653260322130
private theorem box12112_23_gram47_checked : box12112_23_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram46_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram47_run (by decide +kernel)

private def box12112_23_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram46_right.bind (run row12112Orientation.signs 21 0x619491846482814284324281843143214310421040314310403143104031613243816120813260322130))).map Grid.toRows)
private def box12112_23_gram48_run0 : Option (Grid 12) := box12112_23_gram48_run0Rows.map Grid.ofRows
private theorem box12112_23_gram48_run0_eq : (box12112_23_gram46_right.bind (run row12112Orientation.signs 21 0x619491846482814284324281843143214310421040314310403143104031613243816120813260322130)) = box12112_23_gram48_run0 := by decide +kernel

private theorem box12112_23_gram48_run : box12112_23_gram46_right.bind (run row12112Orientation.signs 21 0x619491846482814284324281843143214310421040314310403143104031613243816120813260322130) = box12112_23_gram48_run0 :=
  box12112_23_gram48_run0_eq

def box12112_23_gram48 : Tree 12 := .close 21 0x619491846482814284324281843143214310421040314310403143104031613243816120813260322130
private theorem box12112_23_gram48_checked : box12112_23_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram46_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram48_run (by decide +kernel)

def box12112_23_gram46 : Tree 12 := .split 1 0x4285 2 3 (47322022233016) box12112_23_gram47 box12112_23_gram48
private theorem box12112_23_gram46_checked : box12112_23_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram34_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram46_run box12112_23_gram46_left_eq box12112_23_gram46_right_eq box12112_23_gram47_checked box12112_23_gram48_checked

def box12112_23_gram34 : Tree 12 := .split 1 0x8673 2 8 (-91488981890926) box12112_23_gram35 box12112_23_gram46
private theorem box12112_23_gram34_checked : box12112_23_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram34_run box12112_23_gram34_left_eq box12112_23_gram34_right_eq box12112_23_gram35_checked box12112_23_gram46_checked

def box12112_23_gram24 : Tree 12 := .split 0 0x0 3 6 (-99519470867560) box12112_23_gram25 box12112_23_gram34
private theorem box12112_23_gram24_checked : box12112_23_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram23_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram24_run box12112_23_gram24_left_eq box12112_23_gram24_right_eq box12112_23_gram25_checked box12112_23_gram34_checked

private def box12112_23_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram23_right.bind (run row12112Orientation.signs 9 0x326021307283867372638632653260326320))).map Grid.toRows)
private def box12112_23_gram49_run0 : Option (Grid 12) := box12112_23_gram49_run0Rows.map Grid.ofRows
private theorem box12112_23_gram49_run0_eq : (box12112_23_gram23_right.bind (run row12112Orientation.signs 9 0x326021307283867372638632653260326320)) = box12112_23_gram49_run0 := by decide +kernel

private theorem box12112_23_gram49_run : box12112_23_gram23_right.bind (run row12112Orientation.signs 9 0x326021307283867372638632653260326320) = box12112_23_gram49_run0 :=
  box12112_23_gram49_run0_eq

private def box12112_23_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram49_run0 0 0 2 8 (-91488981890926) false).map Grid.toRows)
private def box12112_23_gram49_left : Option (Grid 12) := box12112_23_gram49_leftRows.map Grid.ofRows
private theorem box12112_23_gram49_left_eq : splitChild? row12112Orientation.signs box12112_23_gram49_run0 0 0 2 8 (-91488981890926) false = box12112_23_gram49_left := by decide +kernel

private def box12112_23_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram49_run0 0 0 2 8 (-91488981890926) true).map Grid.toRows)
private def box12112_23_gram49_right : Option (Grid 12) := box12112_23_gram49_rightRows.map Grid.ofRows
private theorem box12112_23_gram49_right_eq : splitChild? row12112Orientation.signs box12112_23_gram49_run0 0 0 2 8 (-91488981890926) true = box12112_23_gram49_right := by decide +kernel

private def box12112_23_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram49_left.bind (run row12112Orientation.signs 8 0x72969286928595629271768372838632))).map Grid.toRows)
private def box12112_23_gram50_run0 : Option (Grid 12) := box12112_23_gram50_run0Rows.map Grid.ofRows
private theorem box12112_23_gram50_run0_eq : (box12112_23_gram49_left.bind (run row12112Orientation.signs 8 0x72969286928595629271768372838632)) = box12112_23_gram50_run0 := by decide +kernel

private theorem box12112_23_gram50_run : box12112_23_gram49_left.bind (run row12112Orientation.signs 8 0x72969286928595629271768372838632) = box12112_23_gram50_run0 :=
  box12112_23_gram50_run0_eq

def box12112_23_gram50 : Tree 12 := .close 8 0x72969286928595629271768372838632
private theorem box12112_23_gram50_checked : box12112_23_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram49_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram50_run (by decide +kernel)

private def box12112_23_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram49_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_23_gram51_run0 : Option (Grid 12) := box12112_23_gram51_run0Rows.map Grid.ofRows
private theorem box12112_23_gram51_run0_eq : (box12112_23_gram49_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_23_gram51_run0 := by decide +kernel

private theorem box12112_23_gram51_run : box12112_23_gram49_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_23_gram51_run0 :=
  box12112_23_gram51_run0_eq

private def box12112_23_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram51_run0 0 0 2 3 (87493532806937) false).map Grid.toRows)
private def box12112_23_gram51_left : Option (Grid 12) := box12112_23_gram51_leftRows.map Grid.ofRows
private theorem box12112_23_gram51_left_eq : splitChild? row12112Orientation.signs box12112_23_gram51_run0 0 0 2 3 (87493532806937) false = box12112_23_gram51_left := by decide +kernel

private def box12112_23_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram51_run0 0 0 2 3 (87493532806937) true).map Grid.toRows)
private def box12112_23_gram51_right : Option (Grid 12) := box12112_23_gram51_rightRows.map Grid.ofRows
private theorem box12112_23_gram51_right_eq : splitChild? row12112Orientation.signs box12112_23_gram51_run0 0 0 2 3 (87493532806937) true = box12112_23_gram51_right := by decide +kernel

private def box12112_23_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram51_left.bind (run row12112Orientation.signs 17 0x92869276928576837283956286526598829695629271728371839182653281322130))).map Grid.toRows)
private def box12112_23_gram52_run0 : Option (Grid 12) := box12112_23_gram52_run0Rows.map Grid.ofRows
private theorem box12112_23_gram52_run0_eq : (box12112_23_gram51_left.bind (run row12112Orientation.signs 17 0x92869276928576837283956286526598829695629271728371839182653281322130)) = box12112_23_gram52_run0 := by decide +kernel

private theorem box12112_23_gram52_run : box12112_23_gram51_left.bind (run row12112Orientation.signs 17 0x92869276928576837283956286526598829695629271728371839182653281322130) = box12112_23_gram52_run0 :=
  box12112_23_gram52_run0_eq

def box12112_23_gram52 : Tree 12 := .close 17 0x92869276928576837283956286526598829695629271728371839182653281322130
private theorem box12112_23_gram52_checked : box12112_23_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram51_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram52_run (by decide +kernel)

private def box12112_23_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram51_right.bind (run row12112Orientation.signs 12 0x928692769285768372837263956286326532927121306320))).map Grid.toRows)
private def box12112_23_gram53_run0 : Option (Grid 12) := box12112_23_gram53_run0Rows.map Grid.ofRows
private theorem box12112_23_gram53_run0_eq : (box12112_23_gram51_right.bind (run row12112Orientation.signs 12 0x928692769285768372837263956286326532927121306320)) = box12112_23_gram53_run0 := by decide +kernel

private theorem box12112_23_gram53_run : box12112_23_gram51_right.bind (run row12112Orientation.signs 12 0x928692769285768372837263956286326532927121306320) = box12112_23_gram53_run0 :=
  box12112_23_gram53_run0_eq

def box12112_23_gram53 : Tree 12 := .close 12 0x928692769285768372837263956286326532927121306320
private theorem box12112_23_gram53_checked : box12112_23_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram51_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram53_run (by decide +kernel)

def box12112_23_gram51 : Tree 12 := .split 1 0x9286 2 3 (87493532806937) box12112_23_gram52 box12112_23_gram53
private theorem box12112_23_gram51_checked : box12112_23_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram49_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram51_run box12112_23_gram51_left_eq box12112_23_gram51_right_eq box12112_23_gram52_checked box12112_23_gram53_checked

def box12112_23_gram49 : Tree 12 := .split 9 0x326021307283867372638632653260326320 2 8 (-91488981890926) box12112_23_gram50 box12112_23_gram51
private theorem box12112_23_gram49_checked : box12112_23_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram23_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram49_run box12112_23_gram49_left_eq box12112_23_gram49_right_eq box12112_23_gram50_checked box12112_23_gram51_checked

def box12112_23_gram23 : Tree 12 := .split 0 0x0 2 3 (68602220963570) box12112_23_gram24 box12112_23_gram49
private theorem box12112_23_gram23_checked : box12112_23_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram22_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram23_run box12112_23_gram23_left_eq box12112_23_gram23_right_eq box12112_23_gram24_checked box12112_23_gram49_checked

private def box12112_23_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram22_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_23_gram54_run0 : Option (Grid 12) := box12112_23_gram54_run0Rows.map Grid.ofRows
private theorem box12112_23_gram54_run0_eq : (box12112_23_gram22_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram54_run0 := by decide +kernel

private theorem box12112_23_gram54_run : box12112_23_gram22_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram54_run0 :=
  box12112_23_gram54_run0_eq

private def box12112_23_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram54_run0 0 0 2 3 (68602220963570) false).map Grid.toRows)
private def box12112_23_gram54_left : Option (Grid 12) := box12112_23_gram54_leftRows.map Grid.ofRows
private theorem box12112_23_gram54_left_eq : splitChild? row12112Orientation.signs box12112_23_gram54_run0 0 0 2 3 (68602220963570) false = box12112_23_gram54_left := by decide +kernel

private def box12112_23_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram54_run0 0 0 2 3 (68602220963570) true).map Grid.toRows)
private def box12112_23_gram54_right : Option (Grid 12) := box12112_23_gram54_rightRows.map Grid.ofRows
private theorem box12112_23_gram54_right_eq : splitChild? row12112Orientation.signs box12112_23_gram54_run0 0 0 2 3 (68602220963570) true = box12112_23_gram54_right := by decide +kernel

private def box12112_23_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram54_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_23_gram55_run0 : Option (Grid 12) := box12112_23_gram55_run0Rows.map Grid.ofRows
private theorem box12112_23_gram55_run0_eq : (box12112_23_gram54_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_23_gram55_run0 := by decide +kernel

private theorem box12112_23_gram55_run : box12112_23_gram54_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_23_gram55_run0 :=
  box12112_23_gram55_run0_eq

private def box12112_23_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram55_run0 0 0 3 6 (-99519470867560) false).map Grid.toRows)
private def box12112_23_gram55_left : Option (Grid 12) := box12112_23_gram55_leftRows.map Grid.ofRows
private theorem box12112_23_gram55_left_eq : splitChild? row12112Orientation.signs box12112_23_gram55_run0 0 0 3 6 (-99519470867560) false = box12112_23_gram55_left := by decide +kernel

private def box12112_23_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram55_run0 0 0 3 6 (-99519470867560) true).map Grid.toRows)
private def box12112_23_gram55_right : Option (Grid 12) := box12112_23_gram55_rightRows.map Grid.ofRows
private theorem box12112_23_gram55_right_eq : splitChild? row12112Orientation.signs box12112_23_gram55_run0 0 0 3 6 (-99519470867560) true = box12112_23_gram55_right := by decide +kernel

private theorem box12112_23_gram56_run : box12112_23_gram55_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram55_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram55_left

private def box12112_23_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram55_left 0 0 2 8 (-47857542965284) false).map Grid.toRows)
private def box12112_23_gram56_left : Option (Grid 12) := box12112_23_gram56_leftRows.map Grid.ofRows
private theorem box12112_23_gram56_left_eq : splitChild? row12112Orientation.signs box12112_23_gram55_left 0 0 2 8 (-47857542965284) false = box12112_23_gram56_left := by decide +kernel

private def box12112_23_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram55_left 0 0 2 8 (-47857542965284) true).map Grid.toRows)
private def box12112_23_gram56_right : Option (Grid 12) := box12112_23_gram56_rightRows.map Grid.ofRows
private theorem box12112_23_gram56_right_eq : splitChild? row12112Orientation.signs box12112_23_gram55_left 0 0 2 8 (-47857542965284) true = box12112_23_gram56_right := by decide +kernel

private theorem box12112_23_gram57_run : box12112_23_gram56_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram56_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram56_left

private def box12112_23_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram56_left 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram57_left : Option (Grid 12) := box12112_23_gram57_leftRows.map Grid.ofRows
private theorem box12112_23_gram57_left_eq : splitChild? row12112Orientation.signs box12112_23_gram56_left 0 0 2 3 (47322022233016) false = box12112_23_gram57_left := by decide +kernel

private def box12112_23_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram56_left 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram57_right : Option (Grid 12) := box12112_23_gram57_rightRows.map Grid.ofRows
private theorem box12112_23_gram57_right_eq : splitChild? row12112Orientation.signs box12112_23_gram56_left 0 0 2 3 (47322022233016) true = box12112_23_gram57_right := by decide +kernel

private def box12112_23_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram57_left.bind (run row12112Orientation.signs 15 0x843184214321218042989283813281709375807395827532703272832130))).map Grid.toRows)
private def box12112_23_gram58_run0 : Option (Grid 12) := box12112_23_gram58_run0Rows.map Grid.ofRows
private theorem box12112_23_gram58_run0_eq : (box12112_23_gram57_left.bind (run row12112Orientation.signs 15 0x843184214321218042989283813281709375807395827532703272832130)) = box12112_23_gram58_run0 := by decide +kernel

private theorem box12112_23_gram58_run : box12112_23_gram57_left.bind (run row12112Orientation.signs 15 0x843184214321218042989283813281709375807395827532703272832130) = box12112_23_gram58_run0 :=
  box12112_23_gram58_run0_eq

def box12112_23_gram58 : Tree 12 := .close 15 0x843184214321218042989283813281709375807395827532703272832130
private theorem box12112_23_gram58_checked : box12112_23_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram57_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram58_run (by decide +kernel)

private def box12112_23_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram57_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_23_gram59_run0 : Option (Grid 12) := box12112_23_gram59_run0Rows.map Grid.ofRows
private theorem box12112_23_gram59_run0_eq : (box12112_23_gram57_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_23_gram59_run0 := by decide +kernel

private theorem box12112_23_gram59_run : box12112_23_gram57_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_23_gram59_run0 :=
  box12112_23_gram59_run0_eq

def box12112_23_gram59 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_23_gram59_checked : box12112_23_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram57_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram59_run (by decide +kernel)

def box12112_23_gram57 : Tree 12 := .split 0 0x0 2 3 (47322022233016) box12112_23_gram58 box12112_23_gram59
private theorem box12112_23_gram57_checked : box12112_23_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram57_run box12112_23_gram57_left_eq box12112_23_gram57_right_eq box12112_23_gram58_checked box12112_23_gram59_checked

private def box12112_23_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram56_right.bind (run row12112Orientation.signs 12 0x429892839362928393629283937595827582928572835382))).map Grid.toRows)
private def box12112_23_gram60_run0 : Option (Grid 12) := box12112_23_gram60_run0Rows.map Grid.ofRows
private theorem box12112_23_gram60_run0_eq : (box12112_23_gram56_right.bind (run row12112Orientation.signs 12 0x429892839362928393629283937595827582928572835382)) = box12112_23_gram60_run0 := by decide +kernel

private theorem box12112_23_gram60_run : box12112_23_gram56_right.bind (run row12112Orientation.signs 12 0x429892839362928393629283937595827582928572835382) = box12112_23_gram60_run0 :=
  box12112_23_gram60_run0_eq

private def box12112_23_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram60_run0 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram60_left : Option (Grid 12) := box12112_23_gram60_leftRows.map Grid.ofRows
private theorem box12112_23_gram60_left_eq : splitChild? row12112Orientation.signs box12112_23_gram60_run0 0 0 2 3 (47322022233016) false = box12112_23_gram60_left := by decide +kernel

private def box12112_23_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram60_run0 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram60_right : Option (Grid 12) := box12112_23_gram60_rightRows.map Grid.ofRows
private theorem box12112_23_gram60_right_eq : splitChild? row12112Orientation.signs box12112_23_gram60_run0 0 0 2 3 (47322022233016) true = box12112_23_gram60_right := by decide +kernel

private def box12112_23_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram60_left.bind (run row12112Orientation.signs 5 0x84318421432121808132))).map Grid.toRows)
private def box12112_23_gram61_run0 : Option (Grid 12) := box12112_23_gram61_run0Rows.map Grid.ofRows
private theorem box12112_23_gram61_run0_eq : (box12112_23_gram60_left.bind (run row12112Orientation.signs 5 0x84318421432121808132)) = box12112_23_gram61_run0 := by decide +kernel

private theorem box12112_23_gram61_run : box12112_23_gram60_left.bind (run row12112Orientation.signs 5 0x84318421432121808132) = box12112_23_gram61_run0 :=
  box12112_23_gram61_run0_eq

def box12112_23_gram61 : Tree 12 := .close 5 0x84318421432121808132
private theorem box12112_23_gram61_checked : box12112_23_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram60_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram61_run (by decide +kernel)

private def box12112_23_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram60_right.bind (run row12112Orientation.signs 5 0x81438432813243212130))).map Grid.toRows)
private def box12112_23_gram62_run0 : Option (Grid 12) := box12112_23_gram62_run0Rows.map Grid.ofRows
private theorem box12112_23_gram62_run0_eq : (box12112_23_gram60_right.bind (run row12112Orientation.signs 5 0x81438432813243212130)) = box12112_23_gram62_run0 := by decide +kernel

private theorem box12112_23_gram62_run : box12112_23_gram60_right.bind (run row12112Orientation.signs 5 0x81438432813243212130) = box12112_23_gram62_run0 :=
  box12112_23_gram62_run0_eq

def box12112_23_gram62 : Tree 12 := .close 5 0x81438432813243212130
private theorem box12112_23_gram62_checked : box12112_23_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram60_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram62_run (by decide +kernel)

def box12112_23_gram60 : Tree 12 := .split 12 0x429892839362928393629283937595827582928572835382 2 3 (47322022233016) box12112_23_gram61 box12112_23_gram62
private theorem box12112_23_gram60_checked : box12112_23_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram56_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram60_run box12112_23_gram60_left_eq box12112_23_gram60_right_eq box12112_23_gram61_checked box12112_23_gram62_checked

def box12112_23_gram56 : Tree 12 := .split 0 0x0 2 8 (-47857542965284) box12112_23_gram57 box12112_23_gram60
private theorem box12112_23_gram56_checked : box12112_23_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram56_run box12112_23_gram56_left_eq box12112_23_gram56_right_eq box12112_23_gram57_checked box12112_23_gram60_checked

private def box12112_23_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram55_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_23_gram63_run0 : Option (Grid 12) := box12112_23_gram63_run0Rows.map Grid.ofRows
private theorem box12112_23_gram63_run0_eq : (box12112_23_gram55_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_23_gram63_run0 := by decide +kernel

private theorem box12112_23_gram63_run : box12112_23_gram55_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_23_gram63_run0 :=
  box12112_23_gram63_run0_eq

private def box12112_23_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram63_run0 0 0 2 8 (-47857542965284) false).map Grid.toRows)
private def box12112_23_gram63_left : Option (Grid 12) := box12112_23_gram63_leftRows.map Grid.ofRows
private theorem box12112_23_gram63_left_eq : splitChild? row12112Orientation.signs box12112_23_gram63_run0 0 0 2 8 (-47857542965284) false = box12112_23_gram63_left := by decide +kernel

private def box12112_23_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram63_run0 0 0 2 8 (-47857542965284) true).map Grid.toRows)
private def box12112_23_gram63_right : Option (Grid 12) := box12112_23_gram63_rightRows.map Grid.ofRows
private theorem box12112_23_gram63_right_eq : splitChild? row12112Orientation.signs box12112_23_gram63_run0 0 0 2 8 (-47857542965284) true = box12112_23_gram63_right := by decide +kernel

private def box12112_23_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram63_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_23_gram64_run0 : Option (Grid 12) := box12112_23_gram64_run0Rows.map Grid.ofRows
private theorem box12112_23_gram64_run0_eq : (box12112_23_gram63_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_23_gram64_run0 := by decide +kernel

private theorem box12112_23_gram64_run : box12112_23_gram63_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_23_gram64_run0 :=
  box12112_23_gram64_run0_eq

private def box12112_23_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram64_run0 0 0 2 3 (47322022233016) false).map Grid.toRows)
private def box12112_23_gram64_left : Option (Grid 12) := box12112_23_gram64_leftRows.map Grid.ofRows
private theorem box12112_23_gram64_left_eq : splitChild? row12112Orientation.signs box12112_23_gram64_run0 0 0 2 3 (47322022233016) false = box12112_23_gram64_left := by decide +kernel

private def box12112_23_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram64_run0 0 0 2 3 (47322022233016) true).map Grid.toRows)
private def box12112_23_gram64_right : Option (Grid 12) := box12112_23_gram64_rightRows.map Grid.ofRows
private theorem box12112_23_gram64_right_eq : splitChild? row12112Orientation.signs box12112_23_gram64_run0 0 0 2 3 (47322022233016) true = box12112_23_gram64_right := by decide +kernel

private def box12112_23_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram64_left.bind (run row12112Orientation.signs 14 0x84318421432121804298928393628132817070329286728386322130))).map Grid.toRows)
private def box12112_23_gram65_run0 : Option (Grid 12) := box12112_23_gram65_run0Rows.map Grid.ofRows
private theorem box12112_23_gram65_run0_eq : (box12112_23_gram64_left.bind (run row12112Orientation.signs 14 0x84318421432121804298928393628132817070329286728386322130)) = box12112_23_gram65_run0 := by decide +kernel

private theorem box12112_23_gram65_run : box12112_23_gram64_left.bind (run row12112Orientation.signs 14 0x84318421432121804298928393628132817070329286728386322130) = box12112_23_gram65_run0 :=
  box12112_23_gram65_run0_eq

def box12112_23_gram65 : Tree 12 := .close 14 0x84318421432121804298928393628132817070329286728386322130
private theorem box12112_23_gram65_checked : box12112_23_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram64_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram65_run (by decide +kernel)

private def box12112_23_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram64_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_23_gram66_run0 : Option (Grid 12) := box12112_23_gram66_run0Rows.map Grid.ofRows
private theorem box12112_23_gram66_run0_eq : (box12112_23_gram64_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_23_gram66_run0 := by decide +kernel

private theorem box12112_23_gram66_run : box12112_23_gram64_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_23_gram66_run0 :=
  box12112_23_gram66_run0_eq

def box12112_23_gram66 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_23_gram66_checked : box12112_23_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram64_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram66_run (by decide +kernel)

def box12112_23_gram64 : Tree 12 := .split 1 0x8652 2 3 (47322022233016) box12112_23_gram65 box12112_23_gram66
private theorem box12112_23_gram64_checked : box12112_23_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram63_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram64_run box12112_23_gram64_left_eq box12112_23_gram64_right_eq box12112_23_gram65_checked box12112_23_gram66_checked

private def box12112_23_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram63_right.bind (run row12112Orientation.signs 21 0x843184214321218081324298819391839382936292839286937595827562863242857683728365828652))).map Grid.toRows)
private def box12112_23_gram67_run0 : Option (Grid 12) := box12112_23_gram67_run0Rows.map Grid.ofRows
private theorem box12112_23_gram67_run0_eq : (box12112_23_gram63_right.bind (run row12112Orientation.signs 21 0x843184214321218081324298819391839382936292839286937595827562863242857683728365828652)) = box12112_23_gram67_run0 := by decide +kernel

private theorem box12112_23_gram67_run : box12112_23_gram63_right.bind (run row12112Orientation.signs 21 0x843184214321218081324298819391839382936292839286937595827562863242857683728365828652) = box12112_23_gram67_run0 :=
  box12112_23_gram67_run0_eq

def box12112_23_gram67 : Tree 12 := .close 21 0x843184214321218081324298819391839382936292839286937595827562863242857683728365828652
private theorem box12112_23_gram67_checked : box12112_23_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram67_run (by decide +kernel)

def box12112_23_gram63 : Tree 12 := .split 1 0x6532 2 8 (-47857542965284) box12112_23_gram64 box12112_23_gram67
private theorem box12112_23_gram63_checked : box12112_23_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram63_run box12112_23_gram63_left_eq box12112_23_gram63_right_eq box12112_23_gram64_checked box12112_23_gram67_checked

def box12112_23_gram55 : Tree 12 := .split 1 0x2130 3 6 (-99519470867560) box12112_23_gram56 box12112_23_gram63
private theorem box12112_23_gram55_checked : box12112_23_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram54_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram55_run box12112_23_gram55_left_eq box12112_23_gram55_right_eq box12112_23_gram56_checked box12112_23_gram63_checked

private def box12112_23_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram54_right.bind (run row12112Orientation.signs 4 0x4210326021306032))).map Grid.toRows)
private def box12112_23_gram68_run0 : Option (Grid 12) := box12112_23_gram68_run0Rows.map Grid.ofRows
private theorem box12112_23_gram68_run0_eq : (box12112_23_gram54_right.bind (run row12112Orientation.signs 4 0x4210326021306032)) = box12112_23_gram68_run0 := by decide +kernel

private theorem box12112_23_gram68_run : box12112_23_gram54_right.bind (run row12112Orientation.signs 4 0x4210326021306032) = box12112_23_gram68_run0 :=
  box12112_23_gram68_run0_eq

private def box12112_23_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram68_run0 0 0 2 8 (-47857542965284) false).map Grid.toRows)
private def box12112_23_gram68_left : Option (Grid 12) := box12112_23_gram68_leftRows.map Grid.ofRows
private theorem box12112_23_gram68_left_eq : splitChild? row12112Orientation.signs box12112_23_gram68_run0 0 0 2 8 (-47857542965284) false = box12112_23_gram68_left := by decide +kernel

private def box12112_23_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram68_run0 0 0 2 8 (-47857542965284) true).map Grid.toRows)
private def box12112_23_gram68_right : Option (Grid 12) := box12112_23_gram68_rightRows.map Grid.ofRows
private theorem box12112_23_gram68_right_eq : splitChild? row12112Orientation.signs box12112_23_gram68_run0 0 0 2 8 (-47857542965284) true = box12112_23_gram68_right := by decide +kernel

private theorem box12112_23_gram69_run : box12112_23_gram68_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram68_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram68_left

private def box12112_23_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram68_left 0 0 2 3 (87493532806937) false).map Grid.toRows)
private def box12112_23_gram69_left : Option (Grid 12) := box12112_23_gram69_leftRows.map Grid.ofRows
private theorem box12112_23_gram69_left_eq : splitChild? row12112Orientation.signs box12112_23_gram68_left 0 0 2 3 (87493532806937) false = box12112_23_gram69_left := by decide +kernel

private def box12112_23_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram68_left 0 0 2 3 (87493532806937) true).map Grid.toRows)
private def box12112_23_gram69_right : Option (Grid 12) := box12112_23_gram69_rightRows.map Grid.ofRows
private theorem box12112_23_gram69_right_eq : splitChild? row12112Orientation.signs box12112_23_gram68_left 0 0 2 3 (87493532806937) true = box12112_23_gram69_right := by decide +kernel

private def box12112_23_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram69_left.bind (run row12112Orientation.signs 5 0x84318421813243212130))).map Grid.toRows)
private def box12112_23_gram70_run0 : Option (Grid 12) := box12112_23_gram70_run0Rows.map Grid.ofRows
private theorem box12112_23_gram70_run0_eq : (box12112_23_gram69_left.bind (run row12112Orientation.signs 5 0x84318421813243212130)) = box12112_23_gram70_run0 := by decide +kernel

private theorem box12112_23_gram70_run : box12112_23_gram69_left.bind (run row12112Orientation.signs 5 0x84318421813243212130) = box12112_23_gram70_run0 :=
  box12112_23_gram70_run0_eq

def box12112_23_gram70 : Tree 12 := .close 5 0x84318421813243212130
private theorem box12112_23_gram70_checked : box12112_23_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram70_run (by decide +kernel)

private def box12112_23_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram69_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320))).map Grid.toRows)
private def box12112_23_gram71_run0 : Option (Grid 12) := box12112_23_gram71_run0Rows.map Grid.ofRows
private theorem box12112_23_gram71_run0_eq : (box12112_23_gram69_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320)) = box12112_23_gram71_run0 := by decide +kernel

private theorem box12112_23_gram71_run : box12112_23_gram69_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320) = box12112_23_gram71_run0 :=
  box12112_23_gram71_run0_eq

def box12112_23_gram71 : Tree 12 := .close 9 0x843184214321326042108132603221306320
private theorem box12112_23_gram71_checked : box12112_23_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram69_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram71_run (by decide +kernel)

def box12112_23_gram69 : Tree 12 := .split 0 0x0 2 3 (87493532806937) box12112_23_gram70 box12112_23_gram71
private theorem box12112_23_gram69_checked : box12112_23_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram69_run box12112_23_gram69_left_eq box12112_23_gram69_right_eq box12112_23_gram70_checked box12112_23_gram71_checked

private def box12112_23_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram68_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_23_gram72_run0 : Option (Grid 12) := box12112_23_gram72_run0Rows.map Grid.ofRows
private theorem box12112_23_gram72_run0_eq : (box12112_23_gram68_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_23_gram72_run0 := by decide +kernel

private theorem box12112_23_gram72_run : box12112_23_gram68_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_23_gram72_run0 :=
  box12112_23_gram72_run0_eq

def box12112_23_gram72 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_23_gram72_checked : box12112_23_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram68_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram72_run (by decide +kernel)

def box12112_23_gram68 : Tree 12 := .split 4 0x4210326021306032 2 8 (-47857542965284) box12112_23_gram69 box12112_23_gram72
private theorem box12112_23_gram68_checked : box12112_23_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram54_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram68_run box12112_23_gram68_left_eq box12112_23_gram68_right_eq box12112_23_gram69_checked box12112_23_gram72_checked

def box12112_23_gram54 : Tree 12 := .split 1 0x4285 2 3 (68602220963570) box12112_23_gram55 box12112_23_gram68
private theorem box12112_23_gram54_checked : box12112_23_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram22_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram54_run box12112_23_gram54_left_eq box12112_23_gram54_right_eq box12112_23_gram55_checked box12112_23_gram68_checked

def box12112_23_gram22 : Tree 12 := .split 1 0x7263 2 8 (-69673262428105) box12112_23_gram23 box12112_23_gram54
private theorem box12112_23_gram22_checked : box12112_23_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram16_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram22_run box12112_23_gram22_left_eq box12112_23_gram22_right_eq box12112_23_gram23_checked box12112_23_gram54_checked

def box12112_23_gram16 : Tree 12 := .split 0 0x0 3 6 (-123191823551349) box12112_23_gram17 box12112_23_gram22
private theorem box12112_23_gram16_checked : box12112_23_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram16_run box12112_23_gram16_left_eq box12112_23_gram16_right_eq box12112_23_gram17_checked box12112_23_gram22_checked

def box12112_23_gram2 : Tree 12 := .split 4 0x3260603232606032 2 8 (-113304701353747) box12112_23_gram3 box12112_23_gram16
theorem box12112_23_gram2_checked : box12112_23_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram2_run box12112_23_gram2_left_eq box12112_23_gram2_right_eq box12112_23_gram3_checked box12112_23_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
