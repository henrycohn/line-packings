module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram902_right.bind (run row12112Orientation.signs 3 0x613076838673))).map Grid.toRows)
private def box12112_25_gram974_run0 : Option (Grid 12) := box12112_25_gram974_run0Rows.map Grid.ofRows
private theorem box12112_25_gram974_run0_eq : (box12112_25_gram902_right.bind (run row12112Orientation.signs 3 0x613076838673)) = box12112_25_gram974_run0 := by decide +kernel

private theorem box12112_25_gram974_run : box12112_25_gram902_right.bind (run row12112Orientation.signs 3 0x613076838673) = box12112_25_gram974_run0 :=
  box12112_25_gram974_run0_eq

private def box12112_25_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram974_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
private def box12112_25_gram974_left : Option (Grid 12) := box12112_25_gram974_leftRows.map Grid.ofRows
private theorem box12112_25_gram974_left_eq : splitChild? row12112Orientation.signs box12112_25_gram974_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram974_left := by decide +kernel

private def box12112_25_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram974_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
private def box12112_25_gram974_right : Option (Grid 12) := box12112_25_gram974_rightRows.map Grid.ofRows
private theorem box12112_25_gram974_right_eq : splitChild? row12112Orientation.signs box12112_25_gram974_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram974_right := by decide +kernel

private def box12112_25_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram974_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_25_gram975_run0 : Option (Grid 12) := box12112_25_gram975_run0Rows.map Grid.ofRows
private theorem box12112_25_gram975_run0_eq : (box12112_25_gram974_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_25_gram975_run0 := by decide +kernel

private theorem box12112_25_gram975_run : box12112_25_gram974_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_25_gram975_run0 :=
  box12112_25_gram975_run0_eq

private def box12112_25_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram975_run0 0 0 2 3 (59047044670884) false).map Grid.toRows)
private def box12112_25_gram975_left : Option (Grid 12) := box12112_25_gram975_leftRows.map Grid.ofRows
private theorem box12112_25_gram975_left_eq : splitChild? row12112Orientation.signs box12112_25_gram975_run0 0 0 2 3 (59047044670884) false = box12112_25_gram975_left := by decide +kernel

private def box12112_25_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram975_run0 0 0 2 3 (59047044670884) true).map Grid.toRows)
private def box12112_25_gram975_right : Option (Grid 12) := box12112_25_gram975_rightRows.map Grid.ofRows
private theorem box12112_25_gram975_right_eq : splitChild? row12112Orientation.signs box12112_25_gram975_run0 0 0 2 3 (59047044670884) true = box12112_25_gram975_right := by decide +kernel

private def box12112_25_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram975_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_25_gram976_run0 : Option (Grid 12) := box12112_25_gram976_run0Rows.map Grid.ofRows
private theorem box12112_25_gram976_run0_eq : (box12112_25_gram975_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_25_gram976_run0 := by decide +kernel

private theorem box12112_25_gram976_run : box12112_25_gram975_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_25_gram976_run0 :=
  box12112_25_gram976_run0_eq

private def box12112_25_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram976_run0 0 0 3 6 (90524212283026) false).map Grid.toRows)
private def box12112_25_gram976_left : Option (Grid 12) := box12112_25_gram976_leftRows.map Grid.ofRows
private theorem box12112_25_gram976_left_eq : splitChild? row12112Orientation.signs box12112_25_gram976_run0 0 0 3 6 (90524212283026) false = box12112_25_gram976_left := by decide +kernel

private def box12112_25_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram976_run0 0 0 3 6 (90524212283026) true).map Grid.toRows)
private def box12112_25_gram976_right : Option (Grid 12) := box12112_25_gram976_rightRows.map Grid.ofRows
private theorem box12112_25_gram976_right_eq : splitChild? row12112Orientation.signs box12112_25_gram976_run0 0 0 3 6 (90524212283026) true = box12112_25_gram976_right := by decide +kernel

private def box12112_25_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram976_left.bind (run row12112Orientation.signs 10 0x3276768372838632728575638263865286326532))).map Grid.toRows)
private def box12112_25_gram977_run0 : Option (Grid 12) := box12112_25_gram977_run0Rows.map Grid.ofRows
private theorem box12112_25_gram977_run0_eq : (box12112_25_gram976_left.bind (run row12112Orientation.signs 10 0x3276768372838632728575638263865286326532)) = box12112_25_gram977_run0 := by decide +kernel

private theorem box12112_25_gram977_run : box12112_25_gram976_left.bind (run row12112Orientation.signs 10 0x3276768372838632728575638263865286326532) = box12112_25_gram977_run0 :=
  box12112_25_gram977_run0_eq

def box12112_25_gram977 : Tree 12 := .close 10 0x3276768372838632728575638263865286326532
private theorem box12112_25_gram977_checked : box12112_25_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram976_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram977_run (by decide +kernel)

private def box12112_25_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram976_right.bind (run row12112Orientation.signs 12 0x32b77283b2637263b362b3877285b8737563b263b3626532))).map Grid.toRows)
private def box12112_25_gram978_run0 : Option (Grid 12) := box12112_25_gram978_run0Rows.map Grid.ofRows
private theorem box12112_25_gram978_run0_eq : (box12112_25_gram976_right.bind (run row12112Orientation.signs 12 0x32b77283b2637263b362b3877285b8737563b263b3626532)) = box12112_25_gram978_run0 := by decide +kernel

private theorem box12112_25_gram978_run : box12112_25_gram976_right.bind (run row12112Orientation.signs 12 0x32b77283b2637263b362b3877285b8737563b263b3626532) = box12112_25_gram978_run0 :=
  box12112_25_gram978_run0_eq

def box12112_25_gram978 : Tree 12 := .close 12 0x32b77283b2637263b362b3877285b8737563b263b3626532
private theorem box12112_25_gram978_checked : box12112_25_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram976_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram978_run (by decide +kernel)

def box12112_25_gram976 : Tree 12 := .split 1 0xb263 3 6 (90524212283026) box12112_25_gram977 box12112_25_gram978
private theorem box12112_25_gram976_checked : box12112_25_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram975_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram976_run box12112_25_gram976_left_eq box12112_25_gram976_right_eq box12112_25_gram977_checked box12112_25_gram978_checked

private def box12112_25_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram975_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_25_gram979_run0 : Option (Grid 12) := box12112_25_gram979_run0Rows.map Grid.ofRows
private theorem box12112_25_gram979_run0_eq : (box12112_25_gram975_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram979_run0 := by decide +kernel

private theorem box12112_25_gram979_run : box12112_25_gram975_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram979_run0 :=
  box12112_25_gram979_run0_eq

private def box12112_25_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram979_run0 0 0 3 6 (90524212283026) false).map Grid.toRows)
private def box12112_25_gram979_left : Option (Grid 12) := box12112_25_gram979_leftRows.map Grid.ofRows
private theorem box12112_25_gram979_left_eq : splitChild? row12112Orientation.signs box12112_25_gram979_run0 0 0 3 6 (90524212283026) false = box12112_25_gram979_left := by decide +kernel

private def box12112_25_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram979_run0 0 0 3 6 (90524212283026) true).map Grid.toRows)
private def box12112_25_gram979_right : Option (Grid 12) := box12112_25_gram979_rightRows.map Grid.ofRows
private theorem box12112_25_gram979_right_eq : splitChild? row12112Orientation.signs box12112_25_gram979_run0 0 0 3 6 (90524212283026) true = box12112_25_gram979_right := by decide +kernel

private def box12112_25_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram979_left.bind (run row12112Orientation.signs 5 0x76835162653261326032))).map Grid.toRows)
private def box12112_25_gram980_run0 : Option (Grid 12) := box12112_25_gram980_run0Rows.map Grid.ofRows
private theorem box12112_25_gram980_run0_eq : (box12112_25_gram979_left.bind (run row12112Orientation.signs 5 0x76835162653261326032)) = box12112_25_gram980_run0 := by decide +kernel

private theorem box12112_25_gram980_run : box12112_25_gram979_left.bind (run row12112Orientation.signs 5 0x76835162653261326032) = box12112_25_gram980_run0 :=
  box12112_25_gram980_run0_eq

private def box12112_25_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram980_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram980_left : Option (Grid 12) := box12112_25_gram980_leftRows.map Grid.ofRows
private theorem box12112_25_gram980_left_eq : splitChild? row12112Orientation.signs box12112_25_gram980_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram980_left := by decide +kernel

private def box12112_25_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram980_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram980_right : Option (Grid 12) := box12112_25_gram980_rightRows.map Grid.ofRows
private theorem box12112_25_gram980_right_eq : splitChild? row12112Orientation.signs box12112_25_gram980_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram980_right := by decide +kernel

private theorem box12112_25_gram981_run : box12112_25_gram980_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram980_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram980_left

private def box12112_25_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram980_left 0 0 2 3 (75003074830787) false).map Grid.toRows)
private def box12112_25_gram981_left : Option (Grid 12) := box12112_25_gram981_leftRows.map Grid.ofRows
private theorem box12112_25_gram981_left_eq : splitChild? row12112Orientation.signs box12112_25_gram980_left 0 0 2 3 (75003074830787) false = box12112_25_gram981_left := by decide +kernel

private def box12112_25_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram980_left 0 0 2 3 (75003074830787) true).map Grid.toRows)
private def box12112_25_gram981_right : Option (Grid 12) := box12112_25_gram981_rightRows.map Grid.ofRows
private theorem box12112_25_gram981_right_eq : splitChild? row12112Orientation.signs box12112_25_gram980_left 0 0 2 3 (75003074830787) true = box12112_25_gram981_right := by decide +kernel

private def box12112_25_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram981_left.bind (run row12112Orientation.signs 18 0xb372b263b372813286738173b263b37276327132728372857563b2637263b16265326132))).map Grid.toRows)
private def box12112_25_gram982_run0 : Option (Grid 12) := box12112_25_gram982_run0Rows.map Grid.ofRows
private theorem box12112_25_gram982_run0_eq : (box12112_25_gram981_left.bind (run row12112Orientation.signs 18 0xb372b263b372813286738173b263b37276327132728372857563b2637263b16265326132)) = box12112_25_gram982_run0 := by decide +kernel

private theorem box12112_25_gram982_run : box12112_25_gram981_left.bind (run row12112Orientation.signs 18 0xb372b263b372813286738173b263b37276327132728372857563b2637263b16265326132) = box12112_25_gram982_run0 :=
  box12112_25_gram982_run0_eq

private def box12112_25_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram982_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram982_left : Option (Grid 12) := box12112_25_gram982_leftRows.map Grid.ofRows
private theorem box12112_25_gram982_left_eq : splitChild? row12112Orientation.signs box12112_25_gram982_run0 0 0 3 6 (78717578518465) false = box12112_25_gram982_left := by decide +kernel

private def box12112_25_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram982_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram982_right : Option (Grid 12) := box12112_25_gram982_rightRows.map Grid.ofRows
private theorem box12112_25_gram982_right_eq : splitChild? row12112Orientation.signs box12112_25_gram982_run0 0 0 3 6 (78717578518465) true = box12112_25_gram982_right := by decide +kernel

private def box12112_25_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram982_left.bind (run row12112Orientation.signs 28 0xb241b421b4964296b1a5a194b963b563b372936291626532b132613251326481213093865386928632868465b26372638163863265326132))).map Grid.toRows)
private def box12112_25_gram983_run0 : Option (Grid 12) := box12112_25_gram983_run0Rows.map Grid.ofRows
private theorem box12112_25_gram983_run0_eq : (box12112_25_gram982_left.bind (run row12112Orientation.signs 28 0xb241b421b4964296b1a5a194b963b563b372936291626532b132613251326481213093865386928632868465b26372638163863265326132)) = box12112_25_gram983_run0 := by decide +kernel

private theorem box12112_25_gram983_run : box12112_25_gram982_left.bind (run row12112Orientation.signs 28 0xb241b421b4964296b1a5a194b963b563b372936291626532b132613251326481213093865386928632868465b26372638163863265326132) = box12112_25_gram983_run0 :=
  box12112_25_gram983_run0_eq

def box12112_25_gram983 : Tree 12 := .close 28 0xb241b421b4964296b1a5a194b963b563b372936291626532b132613251326481213093865386928632868465b26372638163863265326132
private theorem box12112_25_gram983_checked : box12112_25_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram982_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram983_run (by decide +kernel)

private def box12112_25_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram982_right.bind (run row12112Orientation.signs 11 0xb873b8636382b372b362863282b372b3b873b263b362))).map Grid.toRows)
private def box12112_25_gram984_run0 : Option (Grid 12) := box12112_25_gram984_run0Rows.map Grid.ofRows
private theorem box12112_25_gram984_run0_eq : (box12112_25_gram982_right.bind (run row12112Orientation.signs 11 0xb873b8636382b372b362863282b372b3b873b263b362)) = box12112_25_gram984_run0 := by decide +kernel

private theorem box12112_25_gram984_run : box12112_25_gram982_right.bind (run row12112Orientation.signs 11 0xb873b8636382b372b362863282b372b3b873b263b362) = box12112_25_gram984_run0 :=
  box12112_25_gram984_run0_eq

def box12112_25_gram984 : Tree 12 := .close 11 0xb873b8636382b372b362863282b372b3b873b263b362
private theorem box12112_25_gram984_checked : box12112_25_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram982_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram984_run (by decide +kernel)

def box12112_25_gram982 : Tree 12 := .split 18 0xb372b263b372813286738173b263b37276327132728372857563b2637263b16265326132 3 6 (78717578518465) box12112_25_gram983 box12112_25_gram984
private theorem box12112_25_gram982_checked : box12112_25_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram981_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram982_run box12112_25_gram982_left_eq box12112_25_gram982_right_eq box12112_25_gram983_checked box12112_25_gram984_checked

private def box12112_25_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram981_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063613251322130))).map Grid.toRows)
private def box12112_25_gram985_run0 : Option (Grid 12) := box12112_25_gram985_run0Rows.map Grid.ofRows
private theorem box12112_25_gram985_run0_eq : (box12112_25_gram981_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063613251322130)) = box12112_25_gram985_run0 := by decide +kernel

private theorem box12112_25_gram985_run : box12112_25_gram981_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063613251322130) = box12112_25_gram985_run0 :=
  box12112_25_gram985_run0_eq

private def box12112_25_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram985_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram985_left : Option (Grid 12) := box12112_25_gram985_leftRows.map Grid.ofRows
private theorem box12112_25_gram985_left_eq : splitChild? row12112Orientation.signs box12112_25_gram985_run0 0 0 3 6 (78717578518465) false = box12112_25_gram985_left := by decide +kernel

private def box12112_25_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram985_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram985_right : Option (Grid 12) := box12112_25_gram985_rightRows.map Grid.ofRows
private theorem box12112_25_gram985_right_eq : splitChild? row12112Orientation.signs box12112_25_gram985_run0 0 0 3 6 (78717578518465) true = box12112_25_gram985_right := by decide +kernel

private def box12112_25_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram985_left.bind (run row12112Orientation.signs 13 0x4210439140319362439192717563726393627683916265326132))).map Grid.toRows)
private def box12112_25_gram986_run0 : Option (Grid 12) := box12112_25_gram986_run0Rows.map Grid.ofRows
private theorem box12112_25_gram986_run0_eq : (box12112_25_gram985_left.bind (run row12112Orientation.signs 13 0x4210439140319362439192717563726393627683916265326132)) = box12112_25_gram986_run0 := by decide +kernel

private theorem box12112_25_gram986_run : box12112_25_gram985_left.bind (run row12112Orientation.signs 13 0x4210439140319362439192717563726393627683916265326132) = box12112_25_gram986_run0 :=
  box12112_25_gram986_run0_eq

private def box12112_25_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram986_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram986_left : Option (Grid 12) := box12112_25_gram986_leftRows.map Grid.ofRows
private theorem box12112_25_gram986_left_eq : splitChild? row12112Orientation.signs box12112_25_gram986_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram986_left := by decide +kernel

private def box12112_25_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram986_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram986_right : Option (Grid 12) := box12112_25_gram986_rightRows.map Grid.ofRows
private theorem box12112_25_gram986_right_eq : splitChild? row12112Orientation.signs box12112_25_gram986_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram986_right := by decide +kernel

private def box12112_25_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram986_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_25_gram987_run0 : Option (Grid 12) := box12112_25_gram987_run0Rows.map Grid.ofRows
private theorem box12112_25_gram987_run0_eq : (box12112_25_gram986_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637285)) = box12112_25_gram987_run0 := by decide +kernel

private theorem box12112_25_gram987_run : box12112_25_gram986_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637285) = box12112_25_gram987_run0 :=
  box12112_25_gram987_run0_eq

private def box12112_25_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram987_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram987_left : Option (Grid 12) := box12112_25_gram987_leftRows.map Grid.ofRows
private theorem box12112_25_gram987_left_eq : splitChild? row12112Orientation.signs box12112_25_gram987_run0 0 0 2 3 (82981089910739) false = box12112_25_gram987_left := by decide +kernel

private def box12112_25_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram987_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram987_right : Option (Grid 12) := box12112_25_gram987_rightRows.map Grid.ofRows
private theorem box12112_25_gram987_right_eq : splitChild? row12112Orientation.signs box12112_25_gram987_run0 0 0 2 3 (82981089910739) true = box12112_25_gram987_right := by decide +kernel

private def box12112_25_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram987_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b263b372b172b432645142514321421054bab563b263b372b432403143217285b263b3724391752142107285a19471837563b2637263b3729162815265328132613251322130))).map Grid.toRows)
private def box12112_25_gram988_run0 : Option (Grid 12) := box12112_25_gram988_run0Rows.map Grid.ofRows
private theorem box12112_25_gram988_run0_eq : (box12112_25_gram987_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b263b372b172b432645142514321421054bab563b263b372b432403143217285b263b3724391752142107285a19471837563b2637263b3729162815265328132613251322130)) = box12112_25_gram988_run0 := by decide +kernel

private def box12112_25_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram988_run0.bind (run row12112Orientation.signs 7 0xb241b4214296b1a4b263b372b172))).map Grid.toRows)
private def box12112_25_gram988_run32 : Option (Grid 12) := box12112_25_gram988_run32Rows.map Grid.ofRows
private theorem box12112_25_gram988_run32_eq : (box12112_25_gram988_run0.bind (run row12112Orientation.signs 7 0xb241b4214296b1a4b263b372b172)) = box12112_25_gram988_run32 := by decide +kernel

private theorem box12112_25_gram988_run : box12112_25_gram987_left.bind (run row12112Orientation.signs 39 0xb241b4214296b1a4b263b372b172b432645142514321421054bab563b263b372b432403143217285b263b3724391752142107285a19471837563b2637263b3729162815265328132613251322130) = box12112_25_gram988_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b4214296b1a4b263b372b172b432645142514321421054bab563b263b372b432403143217285b263b3724391752142107285a19471837563b2637263b3729162815265328132613251322130 box12112_25_gram988_run0_eq (box12112_25_gram988_run32_eq)

def box12112_25_gram988 : Tree 12 := .close 39 0xb241b4214296b1a4b263b372b172b432645142514321421054bab563b263b372b432403143217285b263b3724391752142107285a19471837563b2637263b3729162815265328132613251322130
private theorem box12112_25_gram988_checked : box12112_25_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram987_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram988_run (by decide +kernel)

private def box12112_25_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram987_right.bind (run row12112Orientation.signs 20 0xb241b4214263b172b432432164304230b263b3724031432172854251752142107283513260322130))).map Grid.toRows)
private def box12112_25_gram989_run0 : Option (Grid 12) := box12112_25_gram989_run0Rows.map Grid.ofRows
private theorem box12112_25_gram989_run0_eq : (box12112_25_gram987_right.bind (run row12112Orientation.signs 20 0xb241b4214263b172b432432164304230b263b3724031432172854251752142107283513260322130)) = box12112_25_gram989_run0 := by decide +kernel

private theorem box12112_25_gram989_run : box12112_25_gram987_right.bind (run row12112Orientation.signs 20 0xb241b4214263b172b432432164304230b263b3724031432172854251752142107283513260322130) = box12112_25_gram989_run0 :=
  box12112_25_gram989_run0_eq

def box12112_25_gram989 : Tree 12 := .close 20 0xb241b4214263b172b432432164304230b263b3724031432172854251752142107283513260322130
private theorem box12112_25_gram989_checked : box12112_25_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram987_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram989_run (by decide +kernel)

def box12112_25_gram987 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637285 2 3 (82981089910739) box12112_25_gram988 box12112_25_gram989
private theorem box12112_25_gram987_checked : box12112_25_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram986_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram987_run box12112_25_gram987_left_eq box12112_25_gram987_right_eq box12112_25_gram988_checked box12112_25_gram989_checked

private def box12112_25_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram986_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b26372854285))).map Grid.toRows)
private def box12112_25_gram990_run0 : Option (Grid 12) := box12112_25_gram990_run0Rows.map Grid.ofRows
private theorem box12112_25_gram990_run0_eq : (box12112_25_gram986_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b26372854285)) = box12112_25_gram990_run0 := by decide +kernel

private theorem box12112_25_gram990_run : box12112_25_gram986_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b26372854285) = box12112_25_gram990_run0 :=
  box12112_25_gram990_run0_eq

private def box12112_25_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram990_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram990_left : Option (Grid 12) := box12112_25_gram990_leftRows.map Grid.ofRows
private theorem box12112_25_gram990_left_eq : splitChild? row12112Orientation.signs box12112_25_gram990_run0 0 0 2 3 (82981089910739) false = box12112_25_gram990_left := by decide +kernel

private def box12112_25_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram990_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram990_right : Option (Grid 12) := box12112_25_gram990_rightRows.map Grid.ofRows
private theorem box12112_25_gram990_right_eq : splitChild? row12112Orientation.signs box12112_25_gram990_run0 0 0 2 3 (82981089910739) true = box12112_25_gram990_right := by decide +kernel

private def box12112_25_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram990_left.bind (run row12112Orientation.signs 28 0xb483b863846343b2b3728632436143216430613042107283b263726340638453638253826082b37286526532613280326032403143212130))).map Grid.toRows)
private def box12112_25_gram991_run0 : Option (Grid 12) := box12112_25_gram991_run0Rows.map Grid.ofRows
private theorem box12112_25_gram991_run0_eq : (box12112_25_gram990_left.bind (run row12112Orientation.signs 28 0xb483b863846343b2b3728632436143216430613042107283b263726340638453638253826082b37286526532613280326032403143212130)) = box12112_25_gram991_run0 := by decide +kernel

private theorem box12112_25_gram991_run : box12112_25_gram990_left.bind (run row12112Orientation.signs 28 0xb483b863846343b2b3728632436143216430613042107283b263726340638453638253826082b37286526532613280326032403143212130) = box12112_25_gram991_run0 :=
  box12112_25_gram991_run0_eq

def box12112_25_gram991 : Tree 12 := .close 28 0xb483b863846343b2b3728632436143216430613042107283b263726340638453638253826082b37286526532613280326032403143212130
private theorem box12112_25_gram991_checked : box12112_25_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram990_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram991_run (by decide +kernel)

private def box12112_25_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram990_right.bind (run row12112Orientation.signs 31 0xb172b142b432426143216430423072856194b26342634063b372b1724031752143216430423042107285b2637263b3726132513260324031752143212130))).map Grid.toRows)
private def box12112_25_gram992_run0 : Option (Grid 12) := box12112_25_gram992_run0Rows.map Grid.ofRows
private theorem box12112_25_gram992_run0_eq : (box12112_25_gram990_right.bind (run row12112Orientation.signs 31 0xb172b142b432426143216430423072856194b26342634063b372b1724031752143216430423042107285b2637263b3726132513260324031752143212130)) = box12112_25_gram992_run0 := by decide +kernel

private theorem box12112_25_gram992_run : box12112_25_gram990_right.bind (run row12112Orientation.signs 31 0xb172b142b432426143216430423072856194b26342634063b372b1724031752143216430423042107285b2637263b3726132513260324031752143212130) = box12112_25_gram992_run0 :=
  box12112_25_gram992_run0_eq

def box12112_25_gram992 : Tree 12 := .close 31 0xb172b142b432426143216430423072856194b26342634063b372b1724031752143216430423042107285b2637263b3726132513260324031752143212130
private theorem box12112_25_gram992_checked : box12112_25_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram990_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram992_run (by decide +kernel)

def box12112_25_gram990 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b263b372b26372854285 2 3 (82981089910739) box12112_25_gram991 box12112_25_gram992
private theorem box12112_25_gram990_checked : box12112_25_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram986_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram990_run box12112_25_gram990_left_eq box12112_25_gram990_right_eq box12112_25_gram991_checked box12112_25_gram992_checked

def box12112_25_gram986 : Tree 12 := .split 13 0x4210439140319362439192717563726393627683916265326132 2 8 (-106521794291262) box12112_25_gram987 box12112_25_gram990
private theorem box12112_25_gram986_checked : box12112_25_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram985_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram986_run box12112_25_gram986_left_eq box12112_25_gram986_right_eq box12112_25_gram987_checked box12112_25_gram990_checked

private def box12112_25_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram985_right.bind (run row12112Orientation.signs 19 0xb263b37243914210936292714031752172634391728576837563b26393629162653261326032))).map Grid.toRows)
private def box12112_25_gram993_run0 : Option (Grid 12) := box12112_25_gram993_run0Rows.map Grid.ofRows
private theorem box12112_25_gram993_run0_eq : (box12112_25_gram985_right.bind (run row12112Orientation.signs 19 0xb263b37243914210936292714031752172634391728576837563b26393629162653261326032)) = box12112_25_gram993_run0 := by decide +kernel

private theorem box12112_25_gram993_run : box12112_25_gram985_right.bind (run row12112Orientation.signs 19 0xb263b37243914210936292714031752172634391728576837563b26393629162653261326032) = box12112_25_gram993_run0 :=
  box12112_25_gram993_run0_eq

private def box12112_25_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram993_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram993_left : Option (Grid 12) := box12112_25_gram993_leftRows.map Grid.ofRows
private theorem box12112_25_gram993_left_eq : splitChild? row12112Orientation.signs box12112_25_gram993_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram993_left := by decide +kernel

private def box12112_25_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram993_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram993_right : Option (Grid 12) := box12112_25_gram993_rightRows.map Grid.ofRows
private theorem box12112_25_gram993_right_eq : splitChild? row12112Orientation.signs box12112_25_gram993_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram993_right := by decide +kernel

private def box12112_25_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram993_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_25_gram994_run0 : Option (Grid 12) := box12112_25_gram994_run0Rows.map Grid.ofRows
private theorem box12112_25_gram994_run0_eq : (box12112_25_gram993_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_25_gram994_run0 := by decide +kernel

private theorem box12112_25_gram994_run : box12112_25_gram993_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_25_gram994_run0 :=
  box12112_25_gram994_run0_eq

private def box12112_25_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram994_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram994_left : Option (Grid 12) := box12112_25_gram994_leftRows.map Grid.ofRows
private theorem box12112_25_gram994_left_eq : splitChild? row12112Orientation.signs box12112_25_gram994_run0 0 0 2 3 (82981089910739) false = box12112_25_gram994_left := by decide +kernel

private def box12112_25_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram994_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram994_right : Option (Grid 12) := box12112_25_gram994_rightRows.map Grid.ofRows
private theorem box12112_25_gram994_right_eq : splitChild? row12112Orientation.signs box12112_25_gram994_run0 0 0 2 3 (82981089910739) true = box12112_25_gram994_right := by decide +kernel

private def box12112_25_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram994_left.bind (run row12112Orientation.signs 20 0xb241b4214296b263b372b172b432643042107183b26372638163b372815251326032403143212130))).map Grid.toRows)
private def box12112_25_gram995_run0 : Option (Grid 12) := box12112_25_gram995_run0Rows.map Grid.ofRows
private theorem box12112_25_gram995_run0_eq : (box12112_25_gram994_left.bind (run row12112Orientation.signs 20 0xb241b4214296b263b372b172b432643042107183b26372638163b372815251326032403143212130)) = box12112_25_gram995_run0 := by decide +kernel

private theorem box12112_25_gram995_run : box12112_25_gram994_left.bind (run row12112Orientation.signs 20 0xb241b4214296b263b372b172b432643042107183b26372638163b372815251326032403143212130) = box12112_25_gram995_run0 :=
  box12112_25_gram995_run0_eq

def box12112_25_gram995 : Tree 12 := .close 20 0xb241b4214296b263b372b172b432643042107183b26372638163b372815251326032403143212130
private theorem box12112_25_gram995_checked : box12112_25_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram994_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram995_run (by decide +kernel)

private def box12112_25_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram994_right.bind (run row12112Orientation.signs 21 0xb172b142b132b241b42142304296b172b432403143216430423042107283b263b3726032403143212130))).map Grid.toRows)
private def box12112_25_gram996_run0 : Option (Grid 12) := box12112_25_gram996_run0Rows.map Grid.ofRows
private theorem box12112_25_gram996_run0_eq : (box12112_25_gram994_right.bind (run row12112Orientation.signs 21 0xb172b142b132b241b42142304296b172b432403143216430423042107283b263b3726032403143212130)) = box12112_25_gram996_run0 := by decide +kernel

private theorem box12112_25_gram996_run : box12112_25_gram994_right.bind (run row12112Orientation.signs 21 0xb172b142b132b241b42142304296b172b432403143216430423042107283b263b3726032403143212130) = box12112_25_gram996_run0 :=
  box12112_25_gram996_run0_eq

def box12112_25_gram996 : Tree 12 := .close 21 0xb172b142b132b241b42142304296b172b432403143216430423042107283b263b3726032403143212130
private theorem box12112_25_gram996_checked : box12112_25_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram994_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram996_run (by decide +kernel)

def box12112_25_gram994 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (82981089910739) box12112_25_gram995 box12112_25_gram996
private theorem box12112_25_gram994_checked : box12112_25_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram993_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram994_run box12112_25_gram994_left_eq box12112_25_gram994_right_eq box12112_25_gram995_checked box12112_25_gram996_checked

private def box12112_25_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram993_right.bind (run row12112Orientation.signs 25 0xb241b4214296b263b472b372b172b43271327421432164304230421074837283b2638453b3724031432172854285b263b372))).map Grid.toRows)
private def box12112_25_gram997_run0 : Option (Grid 12) := box12112_25_gram997_run0Rows.map Grid.ofRows
private theorem box12112_25_gram997_run0_eq : (box12112_25_gram993_right.bind (run row12112Orientation.signs 25 0xb241b4214296b263b472b372b172b43271327421432164304230421074837283b2638453b3724031432172854285b263b372)) = box12112_25_gram997_run0 := by decide +kernel

private theorem box12112_25_gram997_run : box12112_25_gram993_right.bind (run row12112Orientation.signs 25 0xb241b4214296b263b472b372b172b43271327421432164304230421074837283b2638453b3724031432172854285b263b372) = box12112_25_gram997_run0 :=
  box12112_25_gram997_run0_eq

def box12112_25_gram997 : Tree 12 := .close 25 0xb241b4214296b263b472b372b172b43271327421432164304230421074837283b2638453b3724031432172854285b263b372
private theorem box12112_25_gram997_checked : box12112_25_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram993_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram997_run (by decide +kernel)

def box12112_25_gram993 : Tree 12 := .split 19 0xb263b37243914210936292714031752172634391728576837563b26393629162653261326032 2 8 (-106521794291262) box12112_25_gram994 box12112_25_gram997
private theorem box12112_25_gram993_checked : box12112_25_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram985_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram993_run box12112_25_gram993_left_eq box12112_25_gram993_right_eq box12112_25_gram994_checked box12112_25_gram997_checked

def box12112_25_gram985 : Tree 12 := .split 9 0x9271b160728575637263b063613251322130 3 6 (78717578518465) box12112_25_gram986 box12112_25_gram993
private theorem box12112_25_gram985_checked : box12112_25_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram981_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram985_run box12112_25_gram985_left_eq box12112_25_gram985_right_eq box12112_25_gram986_checked box12112_25_gram993_checked

def box12112_25_gram981 : Tree 12 := .split 0 0x0 2 3 (75003074830787) box12112_25_gram982 box12112_25_gram985
private theorem box12112_25_gram981_checked : box12112_25_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram980_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram981_run box12112_25_gram981_left_eq box12112_25_gram981_right_eq box12112_25_gram982_checked box12112_25_gram985_checked

private def box12112_25_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram980_right.bind (run row12112Orientation.signs 7 0x3182813281308162806286528632))).map Grid.toRows)
private def box12112_25_gram998_run0 : Option (Grid 12) := box12112_25_gram998_run0Rows.map Grid.ofRows
private theorem box12112_25_gram998_run0_eq : (box12112_25_gram980_right.bind (run row12112Orientation.signs 7 0x3182813281308162806286528632)) = box12112_25_gram998_run0 := by decide +kernel

private theorem box12112_25_gram998_run : box12112_25_gram980_right.bind (run row12112Orientation.signs 7 0x3182813281308162806286528632) = box12112_25_gram998_run0 :=
  box12112_25_gram998_run0_eq

def box12112_25_gram998 : Tree 12 := .close 7 0x3182813281308162806286528632
private theorem box12112_25_gram998_checked : box12112_25_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram980_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram998_run (by decide +kernel)

def box12112_25_gram980 : Tree 12 := .split 5 0x76835162653261326032 2 8 (-95180821442664) box12112_25_gram981 box12112_25_gram998
private theorem box12112_25_gram980_checked : box12112_25_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram979_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram980_run box12112_25_gram980_left_eq box12112_25_gram980_right_eq box12112_25_gram981_checked box12112_25_gram998_checked

private def box12112_25_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram979_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032))).map Grid.toRows)
private def box12112_25_gram999_run0 : Option (Grid 12) := box12112_25_gram999_run0Rows.map Grid.ofRows
private theorem box12112_25_gram999_run0_eq : (box12112_25_gram979_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032)) = box12112_25_gram999_run0 := by decide +kernel

private theorem box12112_25_gram999_run : box12112_25_gram979_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032) = box12112_25_gram999_run0 :=
  box12112_25_gram999_run0_eq

private def box12112_25_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram999_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram999_left : Option (Grid 12) := box12112_25_gram999_leftRows.map Grid.ofRows
private theorem box12112_25_gram999_left_eq : splitChild? row12112Orientation.signs box12112_25_gram999_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram999_left := by decide +kernel

private def box12112_25_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram999_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram999_right : Option (Grid 12) := box12112_25_gram999_rightRows.map Grid.ofRows
private theorem box12112_25_gram999_right_eq : splitChild? row12112Orientation.signs box12112_25_gram999_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram999_right := by decide +kernel

private def box12112_25_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram999_left.bind (run row12112Orientation.signs 3 0x512072855063))).map Grid.toRows)
private def box12112_25_gram1000_run0 : Option (Grid 12) := box12112_25_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1000_run0_eq : (box12112_25_gram999_left.bind (run row12112Orientation.signs 3 0x512072855063)) = box12112_25_gram1000_run0 := by decide +kernel

private theorem box12112_25_gram1000_run : box12112_25_gram999_left.bind (run row12112Orientation.signs 3 0x512072855063) = box12112_25_gram1000_run0 :=
  box12112_25_gram1000_run0_eq

private def box12112_25_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1000_run0 0 0 2 3 (75003074830787) false).map Grid.toRows)
private def box12112_25_gram1000_left : Option (Grid 12) := box12112_25_gram1000_leftRows.map Grid.ofRows
private theorem box12112_25_gram1000_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1000_run0 0 0 2 3 (75003074830787) false = box12112_25_gram1000_left := by decide +kernel

private def box12112_25_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1000_run0 0 0 2 3 (75003074830787) true).map Grid.toRows)
private def box12112_25_gram1000_right : Option (Grid 12) := box12112_25_gram1000_rightRows.map Grid.ofRows
private theorem box12112_25_gram1000_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1000_run0 0 0 2 3 (75003074830787) true = box12112_25_gram1000_right := by decide +kernel

private def box12112_25_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1000_left.bind (run row12112Orientation.signs 8 0x72307283708370638062865286326032))).map Grid.toRows)
private def box12112_25_gram1001_run0 : Option (Grid 12) := box12112_25_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1001_run0_eq : (box12112_25_gram1000_left.bind (run row12112Orientation.signs 8 0x72307283708370638062865286326032)) = box12112_25_gram1001_run0 := by decide +kernel

private theorem box12112_25_gram1001_run : box12112_25_gram1000_left.bind (run row12112Orientation.signs 8 0x72307283708370638062865286326032) = box12112_25_gram1001_run0 :=
  box12112_25_gram1001_run0_eq

def box12112_25_gram1001 : Tree 12 := .close 8 0x72307283708370638062865286326032
private theorem box12112_25_gram1001_checked : box12112_25_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1000_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1001_run (by decide +kernel)

private def box12112_25_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1000_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b3624210b263b3724031b263b37243917285936292717521b120b2637263b063425391626132513292712130))).map Grid.toRows)
private def box12112_25_gram1002_run0 : Option (Grid 12) := box12112_25_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1002_run0_eq : (box12112_25_gram1000_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b3624210b263b3724031b263b37243917285936292717521b120b2637263b063425391626132513292712130)) = box12112_25_gram1002_run0 := by decide +kernel

private theorem box12112_25_gram1002_run : box12112_25_gram1000_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b3624210b263b3724031b263b37243917285936292717521b120b2637263b063425391626132513292712130) = box12112_25_gram1002_run0 :=
  box12112_25_gram1002_run0_eq

private def box12112_25_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1002_run0 0 0 3 6 (102330846047587) false).map Grid.toRows)
private def box12112_25_gram1002_left : Option (Grid 12) := box12112_25_gram1002_leftRows.map Grid.ofRows
private theorem box12112_25_gram1002_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1002_run0 0 0 3 6 (102330846047587) false = box12112_25_gram1002_left := by decide +kernel

private def box12112_25_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1002_run0 0 0 3 6 (102330846047587) true).map Grid.toRows)
private def box12112_25_gram1002_right : Option (Grid 12) := box12112_25_gram1002_rightRows.map Grid.ofRows
private theorem box12112_25_gram1002_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1002_run0 0 0 3 6 (102330846047587) true = box12112_25_gram1002_right := by decide +kernel

private def box12112_25_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1002_left.bind (run row12112Orientation.signs 32 0xb172b1424251b241b42154ba429664514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032))).map Grid.toRows)
private def box12112_25_gram1003_run0 : Option (Grid 12) := box12112_25_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1003_run0_eq : (box12112_25_gram1002_left.bind (run row12112Orientation.signs 32 0xb172b1424251b241b42154ba429664514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032)) = box12112_25_gram1003_run0 := by decide +kernel

private def box12112_25_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1003_run0.bind (run row12112Orientation.signs 19 0xb172b1424251b241b42154ba429664514251b42154ba4296b563b263b372b172b362b4324321))).map Grid.toRows)
private def box12112_25_gram1003_run32 : Option (Grid 12) := box12112_25_gram1003_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1003_run32_eq : (box12112_25_gram1003_run0.bind (run row12112Orientation.signs 19 0xb172b1424251b241b42154ba429664514251b42154ba4296b563b263b372b172b362b4324321)) = box12112_25_gram1003_run32 := by decide +kernel

private theorem box12112_25_gram1003_run : box12112_25_gram1002_left.bind (run row12112Orientation.signs 51 0xb172b1424251b241b42154ba429664514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032) = box12112_25_gram1003_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb172b1424251b241b42154ba429664514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032 box12112_25_gram1003_run0_eq (box12112_25_gram1003_run32_eq)

def box12112_25_gram1003 : Tree 12 := .close 51 0xb172b1424251b241b42154ba429664514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b372b3624031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032
private theorem box12112_25_gram1003_checked : box12112_25_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1002_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1003_run (by decide +kernel)

private def box12112_25_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1002_right.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b362b43243214210b263b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263916265326132))).map Grid.toRows)
private def box12112_25_gram1004_run0 : Option (Grid 12) := box12112_25_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1004_run0_eq : (box12112_25_gram1002_right.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b362b43243214210b263b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263916265326132)) = box12112_25_gram1004_run0 := by decide +kernel

private def box12112_25_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1004_run0.bind (run row12112Orientation.signs 8 0xb172b14242b1b241b4214296b172b132))).map Grid.toRows)
private def box12112_25_gram1004_run32 : Option (Grid 12) := box12112_25_gram1004_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1004_run32_eq : (box12112_25_gram1004_run0.bind (run row12112Orientation.signs 8 0xb172b14242b1b241b4214296b172b132)) = box12112_25_gram1004_run32 := by decide +kernel

private theorem box12112_25_gram1004_run : box12112_25_gram1002_right.bind (run row12112Orientation.signs 40 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b362b43243214210b263b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263916265326132) = box12112_25_gram1004_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b362b43243214210b263b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263916265326132 box12112_25_gram1004_run0_eq (box12112_25_gram1004_run32_eq)

def box12112_25_gram1004 : Tree 12 := .close 40 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b362b43243214210b263b372b36240314321b263b372b3624391b2637263b372b36293629271728576837563b2637263916265326132
private theorem box12112_25_gram1004_checked : box12112_25_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1002_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1004_run (by decide +kernel)

def box12112_25_gram1002 : Tree 12 := .split 28 0xb263b372b263b372b263b372b3624210b263b3724031b263b37243917285936292717521b120b2637263b063425391626132513292712130 3 6 (102330846047587) box12112_25_gram1003 box12112_25_gram1004
private theorem box12112_25_gram1002_checked : box12112_25_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1000_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1002_run box12112_25_gram1002_left_eq box12112_25_gram1002_right_eq box12112_25_gram1003_checked box12112_25_gram1004_checked

def box12112_25_gram1000 : Tree 12 := .split 3 0x512072855063 2 3 (75003074830787) box12112_25_gram1001 box12112_25_gram1002
private theorem box12112_25_gram1000_checked : box12112_25_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram999_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1000_run box12112_25_gram1000_left_eq box12112_25_gram1000_right_eq box12112_25_gram1001_checked box12112_25_gram1002_checked

private def box12112_25_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram999_right.bind (run row12112Orientation.signs 6 0x318281328130816280628652))).map Grid.toRows)
private def box12112_25_gram1005_run0 : Option (Grid 12) := box12112_25_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1005_run0_eq : (box12112_25_gram999_right.bind (run row12112Orientation.signs 6 0x318281328130816280628652)) = box12112_25_gram1005_run0 := by decide +kernel

private theorem box12112_25_gram1005_run : box12112_25_gram999_right.bind (run row12112Orientation.signs 6 0x318281328130816280628652) = box12112_25_gram1005_run0 :=
  box12112_25_gram1005_run0_eq

def box12112_25_gram1005 : Tree 12 := .close 6 0x318281328130816280628652
private theorem box12112_25_gram1005_checked : box12112_25_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram999_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1005_run (by decide +kernel)

def box12112_25_gram999 : Tree 12 := .split 6 0x756372637683653261326032 2 8 (-95180821442664) box12112_25_gram1000 box12112_25_gram1005
private theorem box12112_25_gram999_checked : box12112_25_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram979_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram999_run box12112_25_gram999_left_eq box12112_25_gram999_right_eq box12112_25_gram1000_checked box12112_25_gram1005_checked

def box12112_25_gram979 : Tree 12 := .split 1 0x2130 3 6 (90524212283026) box12112_25_gram980 box12112_25_gram999
private theorem box12112_25_gram979_checked : box12112_25_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram975_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram979_run box12112_25_gram979_left_eq box12112_25_gram979_right_eq box12112_25_gram980_checked box12112_25_gram999_checked

def box12112_25_gram975 : Tree 12 := .split 1 0x6582 2 3 (59047044670884) box12112_25_gram976 box12112_25_gram979
private theorem box12112_25_gram975_checked : box12112_25_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram974_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram975_run box12112_25_gram975_left_eq box12112_25_gram975_right_eq box12112_25_gram976_checked box12112_25_gram979_checked

private def box12112_25_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram974_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_25_gram1006_run0 : Option (Grid 12) := box12112_25_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1006_run0_eq : (box12112_25_gram974_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_25_gram1006_run0 := by decide +kernel

private theorem box12112_25_gram1006_run : box12112_25_gram974_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_25_gram1006_run0 :=
  box12112_25_gram1006_run0_eq

private def box12112_25_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1006_run0 0 0 2 3 (59047044670884) false).map Grid.toRows)
private def box12112_25_gram1006_left : Option (Grid 12) := box12112_25_gram1006_leftRows.map Grid.ofRows
private theorem box12112_25_gram1006_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1006_run0 0 0 2 3 (59047044670884) false = box12112_25_gram1006_left := by decide +kernel

private def box12112_25_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1006_run0 0 0 2 3 (59047044670884) true).map Grid.toRows)
private def box12112_25_gram1006_right : Option (Grid 12) := box12112_25_gram1006_rightRows.map Grid.ofRows
private theorem box12112_25_gram1006_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1006_run0 0 0 2 3 (59047044670884) true = box12112_25_gram1006_right := by decide +kernel

private def box12112_25_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1006_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032))).map Grid.toRows)
private def box12112_25_gram1007_run0 : Option (Grid 12) := box12112_25_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1007_run0_eq : (box12112_25_gram1006_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032)) = box12112_25_gram1007_run0 := by decide +kernel

private theorem box12112_25_gram1007_run : box12112_25_gram1006_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032) = box12112_25_gram1007_run0 :=
  box12112_25_gram1007_run0_eq

def box12112_25_gram1007 : Tree 12 := .close 7 0x6052653265825062862060826032
private theorem box12112_25_gram1007_checked : box12112_25_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1006_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1007_run (by decide +kernel)

private def box12112_25_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1006_right.bind (run row12112Orientation.signs 10 0x8321321021866183218381636182813261322130))).map Grid.toRows)
private def box12112_25_gram1008_run0 : Option (Grid 12) := box12112_25_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1008_run0_eq : (box12112_25_gram1006_right.bind (run row12112Orientation.signs 10 0x8321321021866183218381636182813261322130)) = box12112_25_gram1008_run0 := by decide +kernel

private theorem box12112_25_gram1008_run : box12112_25_gram1006_right.bind (run row12112Orientation.signs 10 0x8321321021866183218381636182813261322130) = box12112_25_gram1008_run0 :=
  box12112_25_gram1008_run0_eq

def box12112_25_gram1008 : Tree 12 := .close 10 0x8321321021866183218381636182813261322130
private theorem box12112_25_gram1008_checked : box12112_25_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1006_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1008_run (by decide +kernel)

def box12112_25_gram1006 : Tree 12 := .split 1 0x6582 2 3 (59047044670884) box12112_25_gram1007 box12112_25_gram1008
private theorem box12112_25_gram1006_checked : box12112_25_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram974_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1006_run box12112_25_gram1006_left_eq box12112_25_gram1006_right_eq box12112_25_gram1007_checked box12112_25_gram1008_checked

def box12112_25_gram974 : Tree 12 := .split 3 0x613076838673 2 8 (-72498875745469) box12112_25_gram975 box12112_25_gram1006
theorem box12112_25_gram974_checked : box12112_25_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram902_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram974_run box12112_25_gram974_left_eq box12112_25_gram974_right_eq box12112_25_gram975_checked box12112_25_gram1006_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
