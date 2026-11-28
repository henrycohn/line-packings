module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11302_8_start : Option (Grid 12) := box11302_8_startRows.map Grid.ofRows
private theorem box11302_8_start_eq : (some (angleStart row11302Pattern row11302Cuts (206743370393976, 207112806300908))) = box11302_8_start := by decide +kernel

private def box11302_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_start.bind (run row11302Orientation.signs 5 0x53203210925465422140))).map Grid.toRows)
private def box11302_8_gram0_run0 : Option (Grid 12) := box11302_8_gram0_run0Rows.map Grid.ofRows
private theorem box11302_8_gram0_run0_eq : (box11302_8_start.bind (run row11302Orientation.signs 5 0x53203210925465422140)) = box11302_8_gram0_run0 := by decide +kernel

private theorem box11302_8_gram0_run : box11302_8_start.bind (run row11302Orientation.signs 5 0x53203210925465422140) = box11302_8_gram0_run0 :=
  box11302_8_gram0_run0_eq

private def box11302_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram0_run0 0 0 3 6 (113835126252791) false).map Grid.toRows)
private def box11302_8_gram0_left : Option (Grid 12) := box11302_8_gram0_leftRows.map Grid.ofRows
private theorem box11302_8_gram0_left_eq : splitChild? row11302Orientation.signs box11302_8_gram0_run0 0 0 3 6 (113835126252791) false = box11302_8_gram0_left := by decide +kernel

private def box11302_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram0_run0 0 0 3 6 (113835126252791) true).map Grid.toRows)
private def box11302_8_gram0_right : Option (Grid 12) := box11302_8_gram0_rightRows.map Grid.ofRows
private theorem box11302_8_gram0_right_eq : splitChild? row11302Orientation.signs box11302_8_gram0_run0 0 0 3 6 (113835126252791) true = box11302_8_gram0_right := by decide +kernel

private def box11302_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_8_gram1_run0 : Option (Grid 12) := box11302_8_gram1_run0Rows.map Grid.ofRows
private theorem box11302_8_gram1_run0_eq : (box11302_8_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_8_gram1_run0 := by decide +kernel

private theorem box11302_8_gram1_run : box11302_8_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_8_gram1_run0 :=
  box11302_8_gram1_run0_eq

private def box11302_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram1_run0 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11302_8_gram1_left : Option (Grid 12) := box11302_8_gram1_leftRows.map Grid.ofRows
private theorem box11302_8_gram1_left_eq : splitChild? row11302Orientation.signs box11302_8_gram1_run0 0 0 3 4 (102681399283098) false = box11302_8_gram1_left := by decide +kernel

private def box11302_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram1_run0 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11302_8_gram1_right : Option (Grid 12) := box11302_8_gram1_rightRows.map Grid.ofRows
private theorem box11302_8_gram1_right_eq : splitChild? row11302Orientation.signs box11302_8_gram1_run0 0 0 3 4 (102681399283098) true = box11302_8_gram1_right := by decide +kernel

private def box11302_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram1_left.bind (run row11302Orientation.signs 2 0x53424031))).map Grid.toRows)
private def box11302_8_gram2_run0 : Option (Grid 12) := box11302_8_gram2_run0Rows.map Grid.ofRows
private theorem box11302_8_gram2_run0_eq : (box11302_8_gram1_left.bind (run row11302Orientation.signs 2 0x53424031)) = box11302_8_gram2_run0 := by decide +kernel

private theorem box11302_8_gram2_run : box11302_8_gram1_left.bind (run row11302Orientation.signs 2 0x53424031) = box11302_8_gram2_run0 :=
  box11302_8_gram2_run0_eq

private def box11302_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram2_run0 0 0 3 6 (68033080325441) false).map Grid.toRows)
private def box11302_8_gram2_left : Option (Grid 12) := box11302_8_gram2_leftRows.map Grid.ofRows
private theorem box11302_8_gram2_left_eq : splitChild? row11302Orientation.signs box11302_8_gram2_run0 0 0 3 6 (68033080325441) false = box11302_8_gram2_left := by decide +kernel

private def box11302_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram2_run0 0 0 3 6 (68033080325441) true).map Grid.toRows)
private def box11302_8_gram2_right : Option (Grid 12) := box11302_8_gram2_rightRows.map Grid.ofRows
private theorem box11302_8_gram2_right_eq : splitChild? row11302Orientation.signs box11302_8_gram2_run0 0 0 3 6 (68033080325441) true = box11302_8_gram2_right := by decide +kernel

private def box11302_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031))).map Grid.toRows)
private def box11302_8_gram3_run0 : Option (Grid 12) := box11302_8_gram3_run0Rows.map Grid.ofRows
private theorem box11302_8_gram3_run0_eq : (box11302_8_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031)) = box11302_8_gram3_run0 := by decide +kernel

private theorem box11302_8_gram3_run : box11302_8_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031) = box11302_8_gram3_run0 :=
  box11302_8_gram3_run0_eq

private def box11302_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram3_run0 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11302_8_gram3_left : Option (Grid 12) := box11302_8_gram3_leftRows.map Grid.ofRows
private theorem box11302_8_gram3_left_eq : splitChild? row11302Orientation.signs box11302_8_gram3_run0 0 0 3 4 (62456216840595) false = box11302_8_gram3_left := by decide +kernel

private def box11302_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram3_run0 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11302_8_gram3_right : Option (Grid 12) := box11302_8_gram3_rightRows.map Grid.ofRows
private theorem box11302_8_gram3_right_eq : splitChild? row11302Orientation.signs box11302_8_gram3_run0 0 0 3 4 (62456216840595) true = box11302_8_gram3_right := by decide +kernel

private def box11302_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram3_left.bind (run row11302Orientation.signs 7 0x3210328421848254846385438431))).map Grid.toRows)
private def box11302_8_gram4_run0 : Option (Grid 12) := box11302_8_gram4_run0Rows.map Grid.ofRows
private theorem box11302_8_gram4_run0_eq : (box11302_8_gram3_left.bind (run row11302Orientation.signs 7 0x3210328421848254846385438431)) = box11302_8_gram4_run0 := by decide +kernel

private theorem box11302_8_gram4_run : box11302_8_gram3_left.bind (run row11302Orientation.signs 7 0x3210328421848254846385438431) = box11302_8_gram4_run0 :=
  box11302_8_gram4_run0_eq

def box11302_8_gram4 : Tree 12 := .close 7 0x3210328421848254846385438431
private theorem box11302_8_gram4_checked : box11302_8_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_8_gram4_run (by decide +kernel)

private def box11302_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram3_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_8_gram5_run0 : Option (Grid 12) := box11302_8_gram5_run0Rows.map Grid.ofRows
private theorem box11302_8_gram5_run0_eq : (box11302_8_gram3_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_8_gram5_run0 := by decide +kernel

private theorem box11302_8_gram5_run : box11302_8_gram3_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_8_gram5_run0 :=
  box11302_8_gram5_run0_eq

def box11302_8_gram5 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_8_gram5_checked : box11302_8_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram5_run (by decide +kernel)

def box11302_8_gram3 : Tree 12 := .split 8 0x53988295854084319364816350626031 3 4 (62456216840595) box11302_8_gram4 box11302_8_gram5
private theorem box11302_8_gram3_checked : box11302_8_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_8_gram3_run box11302_8_gram3_left_eq box11302_8_gram3_right_eq box11302_8_gram4_checked box11302_8_gram5_checked

private theorem box11302_8_gram6_run : box11302_8_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_8_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_8_gram2_right

private def box11302_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram2_right 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11302_8_gram6_left : Option (Grid 12) := box11302_8_gram6_leftRows.map Grid.ofRows
private theorem box11302_8_gram6_left_eq : splitChild? row11302Orientation.signs box11302_8_gram2_right 0 0 3 4 (62456216840595) false = box11302_8_gram6_left := by decide +kernel

private def box11302_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram2_right 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11302_8_gram6_right : Option (Grid 12) := box11302_8_gram6_rightRows.map Grid.ofRows
private theorem box11302_8_gram6_right_eq : splitChild? row11302Orientation.signs box11302_8_gram2_right 0 0 3 4 (62456216840595) true = box11302_8_gram6_right := by decide +kernel

private def box11302_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram6_left.bind (run row11302Orientation.signs 8 0x32548230539885403240936450424031))).map Grid.toRows)
private def box11302_8_gram7_run0 : Option (Grid 12) := box11302_8_gram7_run0Rows.map Grid.ofRows
private theorem box11302_8_gram7_run0_eq : (box11302_8_gram6_left.bind (run row11302Orientation.signs 8 0x32548230539885403240936450424031)) = box11302_8_gram7_run0 := by decide +kernel

private theorem box11302_8_gram7_run : box11302_8_gram6_left.bind (run row11302Orientation.signs 8 0x32548230539885403240936450424031) = box11302_8_gram7_run0 :=
  box11302_8_gram7_run0_eq

private def box11302_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram7_run0 0 0 3 6 (90934103289116) false).map Grid.toRows)
private def box11302_8_gram7_left : Option (Grid 12) := box11302_8_gram7_leftRows.map Grid.ofRows
private theorem box11302_8_gram7_left_eq : splitChild? row11302Orientation.signs box11302_8_gram7_run0 0 0 3 6 (90934103289116) false = box11302_8_gram7_left := by decide +kernel

private def box11302_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram7_run0 0 0 3 6 (90934103289116) true).map Grid.toRows)
private def box11302_8_gram7_right : Option (Grid 12) := box11302_8_gram7_rightRows.map Grid.ofRows
private theorem box11302_8_gram7_right_eq : splitChild? row11302Orientation.signs box11302_8_gram7_run0 0 0 3 6 (90934103289116) true = box11302_8_gram7_right := by decide +kernel

private def box11302_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram7_left.bind (run row11302Orientation.signs 5 0x32612130325453989364))).map Grid.toRows)
private def box11302_8_gram8_run0 : Option (Grid 12) := box11302_8_gram8_run0Rows.map Grid.ofRows
private theorem box11302_8_gram8_run0_eq : (box11302_8_gram7_left.bind (run row11302Orientation.signs 5 0x32612130325453989364)) = box11302_8_gram8_run0 := by decide +kernel

private theorem box11302_8_gram8_run : box11302_8_gram7_left.bind (run row11302Orientation.signs 5 0x32612130325453989364) = box11302_8_gram8_run0 :=
  box11302_8_gram8_run0_eq

def box11302_8_gram8 : Tree 12 := .close 5 0x32612130325453989364
private theorem box11302_8_gram8_checked : box11302_8_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_8_gram8_run (by decide +kernel)

private def box11302_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram7_right.bind (run row11302Orientation.signs 32 0x214343525432213032105398936432548542843143212130321053989364325443212130321053989364325485425342826143212130321082959271726182312130321032545342213032105398936481632130))).map Grid.toRows)
private def box11302_8_gram9_run0 : Option (Grid 12) := box11302_8_gram9_run0Rows.map Grid.ofRows
private theorem box11302_8_gram9_run0_eq : (box11302_8_gram7_right.bind (run row11302Orientation.signs 32 0x214343525432213032105398936432548542843143212130321053989364325443212130321053989364325485425342826143212130321082959271726182312130321032545342213032105398936481632130)) = box11302_8_gram9_run0 := by decide +kernel

private def box11302_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram9_run0.bind (run row11302Orientation.signs 10 0x2143435254322130321053989364325485428431))).map Grid.toRows)
private def box11302_8_gram9_run32 : Option (Grid 12) := box11302_8_gram9_run32Rows.map Grid.ofRows
private theorem box11302_8_gram9_run32_eq : (box11302_8_gram9_run0.bind (run row11302Orientation.signs 10 0x2143435254322130321053989364325485428431)) = box11302_8_gram9_run32 := by decide +kernel

private theorem box11302_8_gram9_run : box11302_8_gram7_right.bind (run row11302Orientation.signs 42 0x214343525432213032105398936432548542843143212130321053989364325443212130321053989364325485425342826143212130321082959271726182312130321032545342213032105398936481632130) = box11302_8_gram9_run32 :=
  run_from_eq row11302Orientation.signs 32 10 0x214343525432213032105398936432548542843143212130321053989364325443212130321053989364325485425342826143212130321082959271726182312130321032545342213032105398936481632130 box11302_8_gram9_run0_eq (box11302_8_gram9_run32_eq)

def box11302_8_gram9 : Tree 12 := .close 42 0x214343525432213032105398936432548542843143212130321053989364325443212130321053989364325485425342826143212130321082959271726182312130321032545342213032105398936481632130
private theorem box11302_8_gram9_checked : box11302_8_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram9_run (by decide +kernel)

def box11302_8_gram7 : Tree 12 := .split 8 0x32548230539885403240936450424031 3 6 (90934103289116) box11302_8_gram8 box11302_8_gram9
private theorem box11302_8_gram7_checked : box11302_8_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_8_gram7_run box11302_8_gram7_left_eq box11302_8_gram7_right_eq box11302_8_gram8_checked box11302_8_gram9_checked

private def box11302_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823082959243845085403240936450424031))).map Grid.toRows)
private def box11302_8_gram10_run0 : Option (Grid 12) := box11302_8_gram10_run0Rows.map Grid.ofRows
private theorem box11302_8_gram10_run0_eq : (box11302_8_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823082959243845085403240936450424031)) = box11302_8_gram10_run0 := by decide +kernel

private theorem box11302_8_gram10_run : box11302_8_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823082959243845085403240936450424031) = box11302_8_gram10_run0 :=
  box11302_8_gram10_run0_eq

def box11302_8_gram10 : Tree 12 := .close 11 0x42808240823082959243845085403240936450424031
private theorem box11302_8_gram10_checked : box11302_8_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram10_run (by decide +kernel)

def box11302_8_gram6 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11302_8_gram7 box11302_8_gram10
private theorem box11302_8_gram6_checked : box11302_8_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_8_gram6_run box11302_8_gram6_left_eq box11302_8_gram6_right_eq box11302_8_gram7_checked box11302_8_gram10_checked

def box11302_8_gram2 : Tree 12 := .split 2 0x53424031 3 6 (68033080325441) box11302_8_gram3 box11302_8_gram6
private theorem box11302_8_gram2_checked : box11302_8_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_8_gram2_run box11302_8_gram2_left_eq box11302_8_gram2_right_eq box11302_8_gram3_checked box11302_8_gram6_checked

private def box11302_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_8_gram11_run0 : Option (Grid 12) := box11302_8_gram11_run0Rows.map Grid.ofRows
private theorem box11302_8_gram11_run0_eq : (box11302_8_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_8_gram11_run0 := by decide +kernel

private theorem box11302_8_gram11_run : box11302_8_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_8_gram11_run0 :=
  box11302_8_gram11_run0_eq

def box11302_8_gram11 : Tree 12 := .close 1 0x3041
private theorem box11302_8_gram11_checked : box11302_8_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram11_run (by decide +kernel)

def box11302_8_gram1 : Tree 12 := .split 1 0x5362 3 4 (102681399283098) box11302_8_gram2 box11302_8_gram11
private theorem box11302_8_gram1_checked : box11302_8_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_8_gram1_run box11302_8_gram1_left_eq box11302_8_gram1_right_eq box11302_8_gram2_checked box11302_8_gram11_checked

private def box11302_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram0_right.bind (run row11302Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11302_8_gram12_run0 : Option (Grid 12) := box11302_8_gram12_run0Rows.map Grid.ofRows
private theorem box11302_8_gram12_run0_eq : (box11302_8_gram0_right.bind (run row11302Orientation.signs 1 0x4362)) = box11302_8_gram12_run0 := by decide +kernel

private theorem box11302_8_gram12_run : box11302_8_gram0_right.bind (run row11302Orientation.signs 1 0x4362) = box11302_8_gram12_run0 :=
  box11302_8_gram12_run0_eq

private def box11302_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram12_run0 0 0 3 4 (74469515111850) false).map Grid.toRows)
private def box11302_8_gram12_left : Option (Grid 12) := box11302_8_gram12_leftRows.map Grid.ofRows
private theorem box11302_8_gram12_left_eq : splitChild? row11302Orientation.signs box11302_8_gram12_run0 0 0 3 4 (74469515111850) false = box11302_8_gram12_left := by decide +kernel

private def box11302_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram12_run0 0 0 3 4 (74469515111850) true).map Grid.toRows)
private def box11302_8_gram12_right : Option (Grid 12) := box11302_8_gram12_rightRows.map Grid.ofRows
private theorem box11302_8_gram12_right_eq : splitChild? row11302Orientation.signs box11302_8_gram12_run0 0 0 3 4 (74469515111850) true = box11302_8_gram12_right := by decide +kernel

private def box11302_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram12_left.bind (run row11302Orientation.signs 6 0x213032102130326450424031))).map Grid.toRows)
private def box11302_8_gram13_run0 : Option (Grid 12) := box11302_8_gram13_run0Rows.map Grid.ofRows
private theorem box11302_8_gram13_run0_eq : (box11302_8_gram12_left.bind (run row11302Orientation.signs 6 0x213032102130326450424031)) = box11302_8_gram13_run0 := by decide +kernel

private theorem box11302_8_gram13_run : box11302_8_gram12_left.bind (run row11302Orientation.signs 6 0x213032102130326450424031) = box11302_8_gram13_run0 :=
  box11302_8_gram13_run0_eq

private def box11302_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram13_run0 0 0 3 6 (142522432355474) false).map Grid.toRows)
private def box11302_8_gram13_left : Option (Grid 12) := box11302_8_gram13_leftRows.map Grid.ofRows
private theorem box11302_8_gram13_left_eq : splitChild? row11302Orientation.signs box11302_8_gram13_run0 0 0 3 6 (142522432355474) false = box11302_8_gram13_left := by decide +kernel

private def box11302_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram13_run0 0 0 3 6 (142522432355474) true).map Grid.toRows)
private def box11302_8_gram13_right : Option (Grid 12) := box11302_8_gram13_rightRows.map Grid.ofRows
private theorem box11302_8_gram13_right_eq : splitChild? row11302Orientation.signs box11302_8_gram13_run0 0 0 3 6 (142522432355474) true = box11302_8_gram13_right := by decide +kernel

private theorem box11302_8_gram14_run : box11302_8_gram13_left.bind (run row11302Orientation.signs 0 0x0) = box11302_8_gram13_left :=
  run_from_zero row11302Orientation.signs 0 box11302_8_gram13_left

private def box11302_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram13_left 0 0 3 4 (48350274754971) false).map Grid.toRows)
private def box11302_8_gram14_left : Option (Grid 12) := box11302_8_gram14_leftRows.map Grid.ofRows
private theorem box11302_8_gram14_left_eq : splitChild? row11302Orientation.signs box11302_8_gram13_left 0 0 3 4 (48350274754971) false = box11302_8_gram14_left := by decide +kernel

private def box11302_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram13_left 0 0 3 4 (48350274754971) true).map Grid.toRows)
private def box11302_8_gram14_right : Option (Grid 12) := box11302_8_gram14_rightRows.map Grid.ofRows
private theorem box11302_8_gram14_right_eq : splitChild? row11302Orientation.signs box11302_8_gram13_left 0 0 3 4 (48350274754971) true = box11302_8_gram14_right := by decide +kernel

private def box11302_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram14_left.bind (run row11302Orientation.signs 15 0x321021308295325490839243534285403240539893643264504284314031))).map Grid.toRows)
private def box11302_8_gram15_run0 : Option (Grid 12) := box11302_8_gram15_run0Rows.map Grid.ofRows
private theorem box11302_8_gram15_run0_eq : (box11302_8_gram14_left.bind (run row11302Orientation.signs 15 0x321021308295325490839243534285403240539893643264504284314031)) = box11302_8_gram15_run0 := by decide +kernel

private theorem box11302_8_gram15_run : box11302_8_gram14_left.bind (run row11302Orientation.signs 15 0x321021308295325490839243534285403240539893643264504284314031) = box11302_8_gram15_run0 :=
  box11302_8_gram15_run0_eq

private def box11302_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram15_run0 0 0 3 6 (128178779304132) false).map Grid.toRows)
private def box11302_8_gram15_left : Option (Grid 12) := box11302_8_gram15_leftRows.map Grid.ofRows
private theorem box11302_8_gram15_left_eq : splitChild? row11302Orientation.signs box11302_8_gram15_run0 0 0 3 6 (128178779304132) false = box11302_8_gram15_left := by decide +kernel

private def box11302_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_8_gram15_run0 0 0 3 6 (128178779304132) true).map Grid.toRows)
private def box11302_8_gram15_right : Option (Grid 12) := box11302_8_gram15_rightRows.map Grid.ofRows
private theorem box11302_8_gram15_right_eq : splitChild? row11302Orientation.signs box11302_8_gram15_run0 0 0 3 6 (128178779304132) true = box11302_8_gram15_right := by decide +kernel

private def box11302_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram15_left.bind (run row11302Orientation.signs 18 0x408550848054548384538543534284212130321081628261823121303254539893648163))).map Grid.toRows)
private def box11302_8_gram16_run0 : Option (Grid 12) := box11302_8_gram16_run0Rows.map Grid.ofRows
private theorem box11302_8_gram16_run0_eq : (box11302_8_gram15_left.bind (run row11302Orientation.signs 18 0x408550848054548384538543534284212130321081628261823121303254539893648163)) = box11302_8_gram16_run0 := by decide +kernel

private theorem box11302_8_gram16_run : box11302_8_gram15_left.bind (run row11302Orientation.signs 18 0x408550848054548384538543534284212130321081628261823121303254539893648163) = box11302_8_gram16_run0 :=
  box11302_8_gram16_run0_eq

def box11302_8_gram16 : Tree 12 := .close 18 0x408550848054548384538543534284212130321081628261823121303254539893648163
private theorem box11302_8_gram16_checked : box11302_8_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box11302_8_gram16_run (by decide +kernel)

private def box11302_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram15_right.bind (run row11302Orientation.signs 32 0x6580856086508620652050988295806360829062859085605098829580636543904360829072906285426542534282618231213093643264608372634263816370636031))).map Grid.toRows)
private def box11302_8_gram17_run0 : Option (Grid 12) := box11302_8_gram17_run0Rows.map Grid.ofRows
private theorem box11302_8_gram17_run0_eq : (box11302_8_gram15_right.bind (run row11302Orientation.signs 32 0x6580856086508620652050988295806360829062859085605098829580636543904360829072906285426542534282618231213093643264608372634263816370636031)) = box11302_8_gram17_run0 := by decide +kernel

private def box11302_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram17_run0.bind (run row11302Orientation.signs 2 0x65808560))).map Grid.toRows)
private def box11302_8_gram17_run32 : Option (Grid 12) := box11302_8_gram17_run32Rows.map Grid.ofRows
private theorem box11302_8_gram17_run32_eq : (box11302_8_gram17_run0.bind (run row11302Orientation.signs 2 0x65808560)) = box11302_8_gram17_run32 := by decide +kernel

private theorem box11302_8_gram17_run : box11302_8_gram15_right.bind (run row11302Orientation.signs 34 0x6580856086508620652050988295806360829062859085605098829580636543904360829072906285426542534282618231213093643264608372634263816370636031) = box11302_8_gram17_run32 :=
  run_from_eq row11302Orientation.signs 32 2 0x6580856086508620652050988295806360829062859085605098829580636543904360829072906285426542534282618231213093643264608372634263816370636031 box11302_8_gram17_run0_eq (box11302_8_gram17_run32_eq)

def box11302_8_gram17 : Tree 12 := .close 34 0x6580856086508620652050988295806360829062859085605098829580636543904360829072906285426542534282618231213093643264608372634263816370636031
private theorem box11302_8_gram17_checked : box11302_8_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram17_run (by decide +kernel)

def box11302_8_gram15 : Tree 12 := .split 15 0x321021308295325490839243534285403240539893643264504284314031 3 6 (128178779304132) box11302_8_gram16 box11302_8_gram17
private theorem box11302_8_gram15_checked : box11302_8_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_8_gram15_run box11302_8_gram15_left_eq box11302_8_gram15_right_eq box11302_8_gram16_checked box11302_8_gram17_checked

private def box11302_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram14_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_8_gram18_run0 : Option (Grid 12) := box11302_8_gram18_run0Rows.map Grid.ofRows
private theorem box11302_8_gram18_run0_eq : (box11302_8_gram14_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_8_gram18_run0 := by decide +kernel

private theorem box11302_8_gram18_run : box11302_8_gram14_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_8_gram18_run0 :=
  box11302_8_gram18_run0_eq

def box11302_8_gram18 : Tree 12 := .close 3 0x432032644031
private theorem box11302_8_gram18_checked : box11302_8_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram18_run (by decide +kernel)

def box11302_8_gram14 : Tree 12 := .split 0 0x0 3 4 (48350274754971) box11302_8_gram15 box11302_8_gram18
private theorem box11302_8_gram14_checked : box11302_8_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box11302_8_gram14_run box11302_8_gram14_left_eq box11302_8_gram14_right_eq box11302_8_gram15_checked box11302_8_gram18_checked

private def box11302_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram13_right.bind (run row11302Orientation.signs 32 0x854254818241842154214230213051203210509882953264904390628542514260329241824184318231803140314321854021303210639493643264608384639163816343623261))).map Grid.toRows)
private def box11302_8_gram19_run0 : Option (Grid 12) := box11302_8_gram19_run0Rows.map Grid.ofRows
private theorem box11302_8_gram19_run0_eq : (box11302_8_gram13_right.bind (run row11302Orientation.signs 32 0x854254818241842154214230213051203210509882953264904390628542514260329241824184318231803140314321854021303210639493643264608384639163816343623261)) = box11302_8_gram19_run0 := by decide +kernel

private def box11302_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram19_run0.bind (run row11302Orientation.signs 4 0x8542548182418421))).map Grid.toRows)
private def box11302_8_gram19_run32 : Option (Grid 12) := box11302_8_gram19_run32Rows.map Grid.ofRows
private theorem box11302_8_gram19_run32_eq : (box11302_8_gram19_run0.bind (run row11302Orientation.signs 4 0x8542548182418421)) = box11302_8_gram19_run32 := by decide +kernel

private theorem box11302_8_gram19_run : box11302_8_gram13_right.bind (run row11302Orientation.signs 36 0x854254818241842154214230213051203210509882953264904390628542514260329241824184318231803140314321854021303210639493643264608384639163816343623261) = box11302_8_gram19_run32 :=
  run_from_eq row11302Orientation.signs 32 4 0x854254818241842154214230213051203210509882953264904390628542514260329241824184318231803140314321854021303210639493643264608384639163816343623261 box11302_8_gram19_run0_eq (box11302_8_gram19_run32_eq)

def box11302_8_gram19 : Tree 12 := .close 36 0x854254818241842154214230213051203210509882953264904390628542514260329241824184318231803140314321854021303210639493643264608384639163816343623261
private theorem box11302_8_gram19_checked : box11302_8_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram19_run (by decide +kernel)

def box11302_8_gram13 : Tree 12 := .split 6 0x213032102130326450424031 3 6 (142522432355474) box11302_8_gram14 box11302_8_gram19
private theorem box11302_8_gram13_checked : box11302_8_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11302_8_gram13_run box11302_8_gram13_left_eq box11302_8_gram13_right_eq box11302_8_gram14_checked box11302_8_gram19_checked

private def box11302_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_8_gram12_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_8_gram20_run0 : Option (Grid 12) := box11302_8_gram20_run0Rows.map Grid.ofRows
private theorem box11302_8_gram20_run0_eq : (box11302_8_gram12_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_8_gram20_run0 := by decide +kernel

private theorem box11302_8_gram20_run : box11302_8_gram12_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_8_gram20_run0 :=
  box11302_8_gram20_run0_eq

def box11302_8_gram20 : Tree 12 := .close 2 0x31203264
private theorem box11302_8_gram20_checked : box11302_8_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box11302_8_gram20_run (by decide +kernel)

def box11302_8_gram12 : Tree 12 := .split 1 0x4362 3 4 (74469515111850) box11302_8_gram13 box11302_8_gram20
private theorem box11302_8_gram12_checked : box11302_8_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_8_gram12_run box11302_8_gram12_left_eq box11302_8_gram12_right_eq box11302_8_gram13_checked box11302_8_gram20_checked

def box11302_8_gram0 : Tree 12 := .split 5 0x53203210925465422140 3 6 (113835126252791) box11302_8_gram1 box11302_8_gram12
private theorem box11302_8_gram0_checked : box11302_8_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_8_start = true :=
  Tree.checkToFrom_split_eq box11302_8_gram0_run box11302_8_gram0_left_eq box11302_8_gram0_right_eq box11302_8_gram1_checked box11302_8_gram12_checked

def box11302_8 : CoherenceTree 12 := .box box11302_8_gram0

theorem box11302_8_checked : box11302_8.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11302_8_gram0)
    box11302_8_start_eq box11302_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
