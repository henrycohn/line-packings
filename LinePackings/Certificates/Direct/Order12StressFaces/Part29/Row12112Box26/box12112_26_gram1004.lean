module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram922_right.bind (run row12112Orientation.signs 3 0x613076838673))).map Grid.toRows)
private def box12112_26_gram1004_run0 : Option (Grid 12) := box12112_26_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1004_run0_eq : (box12112_26_gram922_right.bind (run row12112Orientation.signs 3 0x613076838673)) = box12112_26_gram1004_run0 := by decide +kernel

private theorem box12112_26_gram1004_run : box12112_26_gram922_right.bind (run row12112Orientation.signs 3 0x613076838673) = box12112_26_gram1004_run0 :=
  box12112_26_gram1004_run0_eq

private def box12112_26_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1004_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
private def box12112_26_gram1004_left : Option (Grid 12) := box12112_26_gram1004_leftRows.map Grid.ofRows
private theorem box12112_26_gram1004_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1004_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram1004_left := by decide +kernel

private def box12112_26_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1004_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
private def box12112_26_gram1004_right : Option (Grid 12) := box12112_26_gram1004_rightRows.map Grid.ofRows
private theorem box12112_26_gram1004_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1004_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram1004_right := by decide +kernel

private def box12112_26_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1004_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_26_gram1005_run0 : Option (Grid 12) := box12112_26_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1005_run0_eq : (box12112_26_gram1004_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_26_gram1005_run0 := by decide +kernel

private theorem box12112_26_gram1005_run : box12112_26_gram1004_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_26_gram1005_run0 :=
  box12112_26_gram1005_run0_eq

private def box12112_26_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1005_run0 0 0 2 3 (59526091532558) false).map Grid.toRows)
private def box12112_26_gram1005_left : Option (Grid 12) := box12112_26_gram1005_leftRows.map Grid.ofRows
private theorem box12112_26_gram1005_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1005_run0 0 0 2 3 (59526091532558) false = box12112_26_gram1005_left := by decide +kernel

private def box12112_26_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1005_run0 0 0 2 3 (59526091532558) true).map Grid.toRows)
private def box12112_26_gram1005_right : Option (Grid 12) := box12112_26_gram1005_rightRows.map Grid.ofRows
private theorem box12112_26_gram1005_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1005_run0 0 0 2 3 (59526091532558) true = box12112_26_gram1005_right := by decide +kernel

private def box12112_26_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1005_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_26_gram1006_run0 : Option (Grid 12) := box12112_26_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1006_run0_eq : (box12112_26_gram1005_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_26_gram1006_run0 := by decide +kernel

private theorem box12112_26_gram1006_run : box12112_26_gram1005_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_26_gram1006_run0 :=
  box12112_26_gram1006_run0_eq

private def box12112_26_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1006_run0 0 0 3 6 (90857651920362) false).map Grid.toRows)
private def box12112_26_gram1006_left : Option (Grid 12) := box12112_26_gram1006_leftRows.map Grid.ofRows
private theorem box12112_26_gram1006_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1006_run0 0 0 3 6 (90857651920362) false = box12112_26_gram1006_left := by decide +kernel

private def box12112_26_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1006_run0 0 0 3 6 (90857651920362) true).map Grid.toRows)
private def box12112_26_gram1006_right : Option (Grid 12) := box12112_26_gram1006_rightRows.map Grid.ofRows
private theorem box12112_26_gram1006_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1006_run0 0 0 3 6 (90857651920362) true = box12112_26_gram1006_right := by decide +kernel

private def box12112_26_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1006_left.bind (run row12112Orientation.signs 10 0x3276768372838652863272858265756386326532))).map Grid.toRows)
private def box12112_26_gram1007_run0 : Option (Grid 12) := box12112_26_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1007_run0_eq : (box12112_26_gram1006_left.bind (run row12112Orientation.signs 10 0x3276768372838652863272858265756386326532)) = box12112_26_gram1007_run0 := by decide +kernel

private theorem box12112_26_gram1007_run : box12112_26_gram1006_left.bind (run row12112Orientation.signs 10 0x3276768372838652863272858265756386326532) = box12112_26_gram1007_run0 :=
  box12112_26_gram1007_run0_eq

def box12112_26_gram1007 : Tree 12 := .close 10 0x3276768372838652863272858265756386326532
private theorem box12112_26_gram1007_checked : box12112_26_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1006_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1007_run (by decide +kernel)

private def box12112_26_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1006_right.bind (run row12112Orientation.signs 13 0x32b77283b2637263b362b38772857683b8737563b263b3626532))).map Grid.toRows)
private def box12112_26_gram1008_run0 : Option (Grid 12) := box12112_26_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1008_run0_eq : (box12112_26_gram1006_right.bind (run row12112Orientation.signs 13 0x32b77283b2637263b362b38772857683b8737563b263b3626532)) = box12112_26_gram1008_run0 := by decide +kernel

private theorem box12112_26_gram1008_run : box12112_26_gram1006_right.bind (run row12112Orientation.signs 13 0x32b77283b2637263b362b38772857683b8737563b263b3626532) = box12112_26_gram1008_run0 :=
  box12112_26_gram1008_run0_eq

def box12112_26_gram1008 : Tree 12 := .close 13 0x32b77283b2637263b362b38772857683b8737563b263b3626532
private theorem box12112_26_gram1008_checked : box12112_26_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1006_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1008_run (by decide +kernel)

def box12112_26_gram1006 : Tree 12 := .split 1 0xb263 3 6 (90857651920362) box12112_26_gram1007 box12112_26_gram1008
private theorem box12112_26_gram1006_checked : box12112_26_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1005_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1006_run box12112_26_gram1006_left_eq box12112_26_gram1006_right_eq box12112_26_gram1007_checked box12112_26_gram1008_checked

private def box12112_26_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1005_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_26_gram1009_run0 : Option (Grid 12) := box12112_26_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1009_run0_eq : (box12112_26_gram1005_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram1009_run0 := by decide +kernel

private theorem box12112_26_gram1009_run : box12112_26_gram1005_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram1009_run0 :=
  box12112_26_gram1009_run0_eq

private def box12112_26_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1009_run0 0 0 3 6 (90857651920362) false).map Grid.toRows)
private def box12112_26_gram1009_left : Option (Grid 12) := box12112_26_gram1009_leftRows.map Grid.ofRows
private theorem box12112_26_gram1009_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1009_run0 0 0 3 6 (90857651920362) false = box12112_26_gram1009_left := by decide +kernel

private def box12112_26_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1009_run0 0 0 3 6 (90857651920362) true).map Grid.toRows)
private def box12112_26_gram1009_right : Option (Grid 12) := box12112_26_gram1009_rightRows.map Grid.ofRows
private theorem box12112_26_gram1009_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1009_run0 0 0 3 6 (90857651920362) true = box12112_26_gram1009_right := by decide +kernel

private def box12112_26_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1009_left.bind (run row12112Orientation.signs 6 0x512076835063653261326032))).map Grid.toRows)
private def box12112_26_gram1010_run0 : Option (Grid 12) := box12112_26_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1010_run0_eq : (box12112_26_gram1009_left.bind (run row12112Orientation.signs 6 0x512076835063653261326032)) = box12112_26_gram1010_run0 := by decide +kernel

private theorem box12112_26_gram1010_run : box12112_26_gram1009_left.bind (run row12112Orientation.signs 6 0x512076835063653261326032) = box12112_26_gram1010_run0 :=
  box12112_26_gram1010_run0_eq

private def box12112_26_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1010_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram1010_left : Option (Grid 12) := box12112_26_gram1010_leftRows.map Grid.ofRows
private theorem box12112_26_gram1010_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1010_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram1010_left := by decide +kernel

private def box12112_26_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1010_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram1010_right : Option (Grid 12) := box12112_26_gram1010_rightRows.map Grid.ofRows
private theorem box12112_26_gram1010_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1010_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram1010_right := by decide +kernel

private theorem box12112_26_gram1011_run : box12112_26_gram1010_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1010_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1010_left

private def box12112_26_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1010_left 0 0 2 3 (75447991247673) false).map Grid.toRows)
private def box12112_26_gram1011_left : Option (Grid 12) := box12112_26_gram1011_leftRows.map Grid.ofRows
private theorem box12112_26_gram1011_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1010_left 0 0 2 3 (75447991247673) false = box12112_26_gram1011_left := by decide +kernel

private def box12112_26_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1010_left 0 0 2 3 (75447991247673) true).map Grid.toRows)
private def box12112_26_gram1011_right : Option (Grid 12) := box12112_26_gram1011_rightRows.map Grid.ofRows
private theorem box12112_26_gram1011_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1010_left 0 0 2 3 (75447991247673) true = box12112_26_gram1011_right := by decide +kernel

private def box12112_26_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1011_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3729271b263b37291629271b16072857563b2637263b0636532613251322130))).map Grid.toRows)
private def box12112_26_gram1012_run0 : Option (Grid 12) := box12112_26_gram1012_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1012_run0_eq : (box12112_26_gram1011_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3729271b263b37291629271b16072857563b2637263b0636532613251322130)) = box12112_26_gram1012_run0 := by decide +kernel

private theorem box12112_26_gram1012_run : box12112_26_gram1011_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3729271b263b37291629271b16072857563b2637263b0636532613251322130) = box12112_26_gram1012_run0 :=
  box12112_26_gram1012_run0_eq

private def box12112_26_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1012_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram1012_left : Option (Grid 12) := box12112_26_gram1012_leftRows.map Grid.ofRows
private theorem box12112_26_gram1012_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1012_run0 0 0 3 6 (79065890324188) false = box12112_26_gram1012_left := by decide +kernel

private def box12112_26_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1012_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram1012_right : Option (Grid 12) := box12112_26_gram1012_rightRows.map Grid.ofRows
private theorem box12112_26_gram1012_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1012_run0 0 0 3 6 (79065890324188) true = box12112_26_gram1012_right := by decide +kernel

private def box12112_26_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1012_left.bind (run row12112Orientation.signs 31 0xb432423143214296928643b2b372439164814251549695868465b263b3728632813286738173b263b3727632713272837285756372638163936291626132))).map Grid.toRows)
private def box12112_26_gram1013_run0 : Option (Grid 12) := box12112_26_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1013_run0_eq : (box12112_26_gram1012_left.bind (run row12112Orientation.signs 31 0xb432423143214296928643b2b372439164814251549695868465b263b3728632813286738173b263b3727632713272837285756372638163936291626132)) = box12112_26_gram1013_run0 := by decide +kernel

private theorem box12112_26_gram1013_run : box12112_26_gram1012_left.bind (run row12112Orientation.signs 31 0xb432423143214296928643b2b372439164814251549695868465b263b3728632813286738173b263b3727632713272837285756372638163936291626132) = box12112_26_gram1013_run0 :=
  box12112_26_gram1013_run0_eq

def box12112_26_gram1013 : Tree 12 := .close 31 0xb432423143214296928643b2b372439164814251549695868465b263b3728632813286738173b263b3727632713272837285756372638163936291626132
private theorem box12112_26_gram1013_checked : box12112_26_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1012_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1013_run (by decide +kernel)

private def box12112_26_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1012_right.bind (run row12112Orientation.signs 32 0xb194b493b983b963b86343b26382b372b36293628632b432b1324391425193b6549695869286b97686738273b263b3729372b362763292717283b2637263b372b362728576837563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_26_gram1014_run0 : Option (Grid 12) := box12112_26_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1014_run0_eq : (box12112_26_gram1012_right.bind (run row12112Orientation.signs 32 0xb194b493b983b963b86343b26382b372b36293628632b432b1324391425193b6549695869286b97686738273b263b3729372b362763292717283b2637263b372b362728576837563b2637263b372b362916265326132)) = box12112_26_gram1014_run0 := by decide +kernel

private def box12112_26_gram1014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1014_run0.bind (run row12112Orientation.signs 11 0xb194b493b983b963b86343b26382b372b36293628632))).map Grid.toRows)
private def box12112_26_gram1014_run32 : Option (Grid 12) := box12112_26_gram1014_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1014_run32_eq : (box12112_26_gram1014_run0.bind (run row12112Orientation.signs 11 0xb194b493b983b963b86343b26382b372b36293628632)) = box12112_26_gram1014_run32 := by decide +kernel

private theorem box12112_26_gram1014_run : box12112_26_gram1012_right.bind (run row12112Orientation.signs 43 0xb194b493b983b963b86343b26382b372b36293628632b432b1324391425193b6549695869286b97686738273b263b3729372b362763292717283b2637263b372b362728576837563b2637263b372b362916265326132) = box12112_26_gram1014_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb194b493b983b963b86343b26382b372b36293628632b432b1324391425193b6549695869286b97686738273b263b3729372b362763292717283b2637263b372b362728576837563b2637263b372b362916265326132 box12112_26_gram1014_run0_eq (box12112_26_gram1014_run32_eq)

def box12112_26_gram1014 : Tree 12 := .close 43 0xb194b493b983b963b86343b26382b372b36293628632b432b1324391425193b6549695869286b97686738273b263b3729372b362763292717283b2637263b372b362728576837563b2637263b372b362916265326132
private theorem box12112_26_gram1014_checked : box12112_26_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1012_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1014_run (by decide +kernel)

def box12112_26_gram1012 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b3729271b263b37291629271b16072857563b2637263b0636532613251322130 3 6 (79065890324188) box12112_26_gram1013 box12112_26_gram1014
private theorem box12112_26_gram1012_checked : box12112_26_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1011_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1012_run box12112_26_gram1012_left_eq box12112_26_gram1012_right_eq box12112_26_gram1013_checked box12112_26_gram1014_checked

private def box12112_26_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1011_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253513260322130))).map Grid.toRows)
private def box12112_26_gram1015_run0 : Option (Grid 12) := box12112_26_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1015_run0_eq : (box12112_26_gram1011_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253513260322130)) = box12112_26_gram1015_run0 := by decide +kernel

private theorem box12112_26_gram1015_run : box12112_26_gram1011_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253513260322130) = box12112_26_gram1015_run0 :=
  box12112_26_gram1015_run0_eq

private def box12112_26_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1015_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram1015_left : Option (Grid 12) := box12112_26_gram1015_leftRows.map Grid.ofRows
private theorem box12112_26_gram1015_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1015_run0 0 0 3 6 (79065890324188) false = box12112_26_gram1015_left := by decide +kernel

private def box12112_26_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1015_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram1015_right : Option (Grid 12) := box12112_26_gram1015_rightRows.map Grid.ofRows
private theorem box12112_26_gram1015_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1015_run0 0 0 3 6 (79065890324188) true = box12112_26_gram1015_right := by decide +kernel

private def box12112_26_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1015_left.bind (run row12112Orientation.signs 10 0x4210439175637263936292717683916265326132))).map Grid.toRows)
private def box12112_26_gram1016_run0 : Option (Grid 12) := box12112_26_gram1016_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1016_run0_eq : (box12112_26_gram1015_left.bind (run row12112Orientation.signs 10 0x4210439175637263936292717683916265326132)) = box12112_26_gram1016_run0 := by decide +kernel

private theorem box12112_26_gram1016_run : box12112_26_gram1015_left.bind (run row12112Orientation.signs 10 0x4210439175637263936292717683916265326132) = box12112_26_gram1016_run0 :=
  box12112_26_gram1016_run0_eq

private def box12112_26_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1016_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram1016_left : Option (Grid 12) := box12112_26_gram1016_leftRows.map Grid.ofRows
private theorem box12112_26_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1016_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram1016_left := by decide +kernel

private def box12112_26_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1016_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram1016_right : Option (Grid 12) := box12112_26_gram1016_rightRows.map Grid.ofRows
private theorem box12112_26_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1016_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram1016_right := by decide +kernel

private def box12112_26_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1016_left.bind (run row12112Orientation.signs 8 0xb263b3724031b263b3727285b2637521))).map Grid.toRows)
private def box12112_26_gram1017_run0 : Option (Grid 12) := box12112_26_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1017_run0_eq : (box12112_26_gram1016_left.bind (run row12112Orientation.signs 8 0xb263b3724031b263b3727285b2637521)) = box12112_26_gram1017_run0 := by decide +kernel

private theorem box12112_26_gram1017_run : box12112_26_gram1016_left.bind (run row12112Orientation.signs 8 0xb263b3724031b263b3727285b2637521) = box12112_26_gram1017_run0 :=
  box12112_26_gram1017_run0_eq

private def box12112_26_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1017_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram1017_left : Option (Grid 12) := box12112_26_gram1017_leftRows.map Grid.ofRows
private theorem box12112_26_gram1017_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1017_run0 0 0 2 3 (83408941105231) false = box12112_26_gram1017_left := by decide +kernel

private def box12112_26_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1017_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram1017_right : Option (Grid 12) := box12112_26_gram1017_rightRows.map Grid.ofRows
private theorem box12112_26_gram1017_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1017_run0 0 0 2 3 (83408941105231) true = box12112_26_gram1017_right := by decide +kernel

private def box12112_26_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1017_left.bind (run row12112Orientation.signs 32 0xb162b142b1324251b241b421423054ba4296b172b4324031432164304210b563b263b372403143217285b263b372439175214210728571837563b2637263b37291628152653281326132513260322130))).map Grid.toRows)
private def box12112_26_gram1018_run0 : Option (Grid 12) := box12112_26_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1018_run0_eq : (box12112_26_gram1017_left.bind (run row12112Orientation.signs 32 0xb162b142b1324251b241b421423054ba4296b172b4324031432164304210b563b263b372403143217285b263b372439175214210728571837563b2637263b37291628152653281326132513260322130)) = box12112_26_gram1018_run0 := by decide +kernel

private def box12112_26_gram1018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1018_run0.bind (run row12112Orientation.signs 8 0xb162b142b1324251b241b421423054ba))).map Grid.toRows)
private def box12112_26_gram1018_run32 : Option (Grid 12) := box12112_26_gram1018_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1018_run32_eq : (box12112_26_gram1018_run0.bind (run row12112Orientation.signs 8 0xb162b142b1324251b241b421423054ba)) = box12112_26_gram1018_run32 := by decide +kernel

private theorem box12112_26_gram1018_run : box12112_26_gram1017_left.bind (run row12112Orientation.signs 40 0xb162b142b1324251b241b421423054ba4296b172b4324031432164304210b563b263b372403143217285b263b372439175214210728571837563b2637263b37291628152653281326132513260322130) = box12112_26_gram1018_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb162b142b1324251b241b421423054ba4296b172b4324031432164304210b563b263b372403143217285b263b372439175214210728571837563b2637263b37291628152653281326132513260322130 box12112_26_gram1018_run0_eq (box12112_26_gram1018_run32_eq)

def box12112_26_gram1018 : Tree 12 := .close 40 0xb162b142b1324251b241b421423054ba4296b172b4324031432164304210b563b263b372403143217285b263b372439175214210728571837563b2637263b37291628152653281326132513260322130
private theorem box12112_26_gram1018_checked : box12112_26_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1017_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1018_run (by decide +kernel)

private def box12112_26_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1017_right.bind (run row12112Orientation.signs 25 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372439142517521421072839362513260322130))).map Grid.toRows)
private def box12112_26_gram1019_run0 : Option (Grid 12) := box12112_26_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1019_run0_eq : (box12112_26_gram1017_right.bind (run row12112Orientation.signs 25 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372439142517521421072839362513260322130)) = box12112_26_gram1019_run0 := by decide +kernel

private theorem box12112_26_gram1019_run : box12112_26_gram1017_right.bind (run row12112Orientation.signs 25 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372439142517521421072839362513260322130) = box12112_26_gram1019_run0 :=
  box12112_26_gram1019_run0_eq

def box12112_26_gram1019 : Tree 12 := .close 25 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b372439142517521421072839362513260322130
private theorem box12112_26_gram1019_checked : box12112_26_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1017_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1019_run (by decide +kernel)

def box12112_26_gram1017 : Tree 12 := .split 8 0xb263b3724031b263b3727285b2637521 2 3 (83408941105231) box12112_26_gram1018 box12112_26_gram1019
private theorem box12112_26_gram1017_checked : box12112_26_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1016_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1017_run box12112_26_gram1017_left_eq box12112_26_gram1017_right_eq box12112_26_gram1018_checked box12112_26_gram1019_checked

private def box12112_26_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1016_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b37272854285b263))).map Grid.toRows)
private def box12112_26_gram1020_run0 : Option (Grid 12) := box12112_26_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1020_run0_eq : (box12112_26_gram1016_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b37272854285b263)) = box12112_26_gram1020_run0 := by decide +kernel

private theorem box12112_26_gram1020_run : box12112_26_gram1016_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b263b37272854285b263) = box12112_26_gram1020_run0 :=
  box12112_26_gram1020_run0_eq

private def box12112_26_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1020_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram1020_left : Option (Grid 12) := box12112_26_gram1020_leftRows.map Grid.ofRows
private theorem box12112_26_gram1020_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1020_run0 0 0 2 3 (83408941105231) false = box12112_26_gram1020_left := by decide +kernel

private def box12112_26_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1020_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram1020_right : Option (Grid 12) := box12112_26_gram1020_rightRows.map Grid.ofRows
private theorem box12112_26_gram1020_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1020_run0 0 0 2 3 (83408941105231) true = box12112_26_gram1020_right := by decide +kernel

private def box12112_26_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1020_left.bind (run row12112Orientation.signs 21 0x42b3b483b863b26342638453b37243216430423042107283b26372636382538286526532403143212130))).map Grid.toRows)
private def box12112_26_gram1021_run0 : Option (Grid 12) := box12112_26_gram1021_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1021_run0_eq : (box12112_26_gram1020_left.bind (run row12112Orientation.signs 21 0x42b3b483b863b26342638453b37243216430423042107283b26372636382538286526532403143212130)) = box12112_26_gram1021_run0 := by decide +kernel

private theorem box12112_26_gram1021_run : box12112_26_gram1020_left.bind (run row12112Orientation.signs 21 0x42b3b483b863b26342638453b37243216430423042107283b26372636382538286526532403143212130) = box12112_26_gram1021_run0 :=
  box12112_26_gram1021_run0_eq

def box12112_26_gram1021 : Tree 12 := .close 21 0x42b3b483b863b26342638453b37243216430423042107283b26372636382538286526532403143212130
private theorem box12112_26_gram1021_checked : box12112_26_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1020_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1021_run (by decide +kernel)

private def box12112_26_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1020_right.bind (run row12112Orientation.signs 32 0xb142b4324261643042306194b26342634063b372b17240314321643042304210b263b372403143217285b263b3724391752142107285b2637263b372936261325132603275212130))).map Grid.toRows)
private def box12112_26_gram1022_run0 : Option (Grid 12) := box12112_26_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1022_run0_eq : (box12112_26_gram1020_right.bind (run row12112Orientation.signs 32 0xb142b4324261643042306194b26342634063b372b17240314321643042304210b263b372403143217285b263b3724391752142107285b2637263b372936261325132603275212130)) = box12112_26_gram1022_run0 := by decide +kernel

private def box12112_26_gram1022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1022_run0.bind (run row12112Orientation.signs 4 0xb142b43242616430))).map Grid.toRows)
private def box12112_26_gram1022_run32 : Option (Grid 12) := box12112_26_gram1022_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1022_run32_eq : (box12112_26_gram1022_run0.bind (run row12112Orientation.signs 4 0xb142b43242616430)) = box12112_26_gram1022_run32 := by decide +kernel

private theorem box12112_26_gram1022_run : box12112_26_gram1020_right.bind (run row12112Orientation.signs 36 0xb142b4324261643042306194b26342634063b372b17240314321643042304210b263b372403143217285b263b3724391752142107285b2637263b372936261325132603275212130) = box12112_26_gram1022_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb142b4324261643042306194b26342634063b372b17240314321643042304210b263b372403143217285b263b3724391752142107285b2637263b372936261325132603275212130 box12112_26_gram1022_run0_eq (box12112_26_gram1022_run32_eq)

def box12112_26_gram1022 : Tree 12 := .close 36 0xb142b4324261643042306194b26342634063b372b17240314321643042304210b263b372403143217285b263b3724391752142107285b2637263b372936261325132603275212130
private theorem box12112_26_gram1022_checked : box12112_26_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1020_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1022_run (by decide +kernel)

def box12112_26_gram1020 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b263b37272854285b263 2 3 (83408941105231) box12112_26_gram1021 box12112_26_gram1022
private theorem box12112_26_gram1020_checked : box12112_26_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1016_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1020_run box12112_26_gram1020_left_eq box12112_26_gram1020_right_eq box12112_26_gram1021_checked box12112_26_gram1022_checked

def box12112_26_gram1016 : Tree 12 := .split 10 0x4210439175637263936292717683916265326132 2 8 (-106910469005981) box12112_26_gram1017 box12112_26_gram1020
private theorem box12112_26_gram1016_checked : box12112_26_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1015_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1016_run box12112_26_gram1016_left_eq box12112_26_gram1016_right_eq box12112_26_gram1017_checked box12112_26_gram1020_checked

private def box12112_26_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1015_right.bind (run row12112Orientation.signs 13 0x4210439140319362439192717521726393627683916261326032))).map Grid.toRows)
private def box12112_26_gram1023_run0 : Option (Grid 12) := box12112_26_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1023_run0_eq : (box12112_26_gram1015_right.bind (run row12112Orientation.signs 13 0x4210439140319362439192717521726393627683916261326032)) = box12112_26_gram1023_run0 := by decide +kernel

private theorem box12112_26_gram1023_run : box12112_26_gram1015_right.bind (run row12112Orientation.signs 13 0x4210439140319362439192717521726393627683916261326032) = box12112_26_gram1023_run0 :=
  box12112_26_gram1023_run0_eq

private def box12112_26_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1023_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram1023_left : Option (Grid 12) := box12112_26_gram1023_leftRows.map Grid.ofRows
private theorem box12112_26_gram1023_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1023_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram1023_left := by decide +kernel

private def box12112_26_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1023_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram1023_right : Option (Grid 12) := box12112_26_gram1023_rightRows.map Grid.ofRows
private theorem box12112_26_gram1023_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1023_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram1023_right := by decide +kernel

private def box12112_26_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1023_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_26_gram1024_run0 : Option (Grid 12) := box12112_26_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1024_run0_eq : (box12112_26_gram1023_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_26_gram1024_run0 := by decide +kernel

private theorem box12112_26_gram1024_run : box12112_26_gram1023_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_26_gram1024_run0 :=
  box12112_26_gram1024_run0_eq

private def box12112_26_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1024_run0 0 0 2 3 (83408941105231) false).map Grid.toRows)
private def box12112_26_gram1024_left : Option (Grid 12) := box12112_26_gram1024_leftRows.map Grid.ofRows
private theorem box12112_26_gram1024_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1024_run0 0 0 2 3 (83408941105231) false = box12112_26_gram1024_left := by decide +kernel

private def box12112_26_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1024_run0 0 0 2 3 (83408941105231) true).map Grid.toRows)
private def box12112_26_gram1024_right : Option (Grid 12) := box12112_26_gram1024_rightRows.map Grid.ofRows
private theorem box12112_26_gram1024_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1024_run0 0 0 2 3 (83408941105231) true = box12112_26_gram1024_right := by decide +kernel

private def box12112_26_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1024_left.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4326451425154ba7183b563b2638163b37281526532b4326132513243212130))).map Grid.toRows)
private def box12112_26_gram1025_run0 : Option (Grid 12) := box12112_26_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1025_run0_eq : (box12112_26_gram1024_left.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4326451425154ba7183b563b2638163b37281526532b4326132513243212130)) = box12112_26_gram1025_run0 := by decide +kernel

private theorem box12112_26_gram1025_run : box12112_26_gram1024_left.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4326451425154ba7183b563b2638163b37281526532b4326132513243212130) = box12112_26_gram1025_run0 :=
  box12112_26_gram1025_run0_eq

def box12112_26_gram1025 : Tree 12 := .close 20 0xb241b4214296b172b4326451425154ba7183b563b2638163b37281526532b4326132513243212130
private theorem box12112_26_gram1025_checked : box12112_26_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1024_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1025_run (by decide +kernel)

private def box12112_26_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1024_right.bind (run row12112Orientation.signs 27 0xb172b142b4324251b241b421432154ba4296b563b372b172b43243216430423042107283b2634253b372653251326032403143212130))).map Grid.toRows)
private def box12112_26_gram1026_run0 : Option (Grid 12) := box12112_26_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1026_run0_eq : (box12112_26_gram1024_right.bind (run row12112Orientation.signs 27 0xb172b142b4324251b241b421432154ba4296b563b372b172b43243216430423042107283b2634253b372653251326032403143212130)) = box12112_26_gram1026_run0 := by decide +kernel

private theorem box12112_26_gram1026_run : box12112_26_gram1024_right.bind (run row12112Orientation.signs 27 0xb172b142b4324251b241b421432154ba4296b563b372b172b43243216430423042107283b2634253b372653251326032403143212130) = box12112_26_gram1026_run0 :=
  box12112_26_gram1026_run0_eq

def box12112_26_gram1026 : Tree 12 := .close 27 0xb172b142b4324251b241b421432154ba4296b563b372b172b43243216430423042107283b2634253b372653251326032403143212130
private theorem box12112_26_gram1026_checked : box12112_26_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1024_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1026_run (by decide +kernel)

def box12112_26_gram1024 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (83408941105231) box12112_26_gram1025 box12112_26_gram1026
private theorem box12112_26_gram1024_checked : box12112_26_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1023_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1024_run box12112_26_gram1024_left_eq box12112_26_gram1024_right_eq box12112_26_gram1025_checked box12112_26_gram1026_checked

private def box12112_26_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1023_right.bind (run row12112Orientation.signs 30 0xb172b142b432b241b42143214230b2634263b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263))).map Grid.toRows)
private def box12112_26_gram1027_run0 : Option (Grid 12) := box12112_26_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1027_run0_eq : (box12112_26_gram1023_right.bind (run row12112Orientation.signs 30 0xb172b142b432b241b42143214230b2634263b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263)) = box12112_26_gram1027_run0 := by decide +kernel

private theorem box12112_26_gram1027_run : box12112_26_gram1023_right.bind (run row12112Orientation.signs 30 0xb172b142b432b241b42143214230b2634263b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263) = box12112_26_gram1027_run0 :=
  box12112_26_gram1027_run0_eq

def box12112_26_gram1027 : Tree 12 := .close 30 0xb172b142b432b241b42143214230b2634263b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263
private theorem box12112_26_gram1027_checked : box12112_26_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1023_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1027_run (by decide +kernel)

def box12112_26_gram1023 : Tree 12 := .split 13 0x4210439140319362439192717521726393627683916261326032 2 8 (-106910469005981) box12112_26_gram1024 box12112_26_gram1027
private theorem box12112_26_gram1023_checked : box12112_26_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1015_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1023_run box12112_26_gram1023_left_eq box12112_26_gram1023_right_eq box12112_26_gram1024_checked box12112_26_gram1027_checked

def box12112_26_gram1015 : Tree 12 := .split 10 0x9271b160728575637263b0634253513260322130 3 6 (79065890324188) box12112_26_gram1016 box12112_26_gram1023
private theorem box12112_26_gram1015_checked : box12112_26_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1011_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1015_run box12112_26_gram1015_left_eq box12112_26_gram1015_right_eq box12112_26_gram1016_checked box12112_26_gram1023_checked

def box12112_26_gram1011 : Tree 12 := .split 0 0x0 2 3 (75447991247673) box12112_26_gram1012 box12112_26_gram1015
private theorem box12112_26_gram1011_checked : box12112_26_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1010_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1011_run box12112_26_gram1011_left_eq box12112_26_gram1011_right_eq box12112_26_gram1012_checked box12112_26_gram1015_checked

private def box12112_26_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1010_right.bind (run row12112Orientation.signs 9 0x318281323260813060828162806286528632))).map Grid.toRows)
private def box12112_26_gram1028_run0 : Option (Grid 12) := box12112_26_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1028_run0_eq : (box12112_26_gram1010_right.bind (run row12112Orientation.signs 9 0x318281323260813060828162806286528632)) = box12112_26_gram1028_run0 := by decide +kernel

private theorem box12112_26_gram1028_run : box12112_26_gram1010_right.bind (run row12112Orientation.signs 9 0x318281323260813060828162806286528632) = box12112_26_gram1028_run0 :=
  box12112_26_gram1028_run0_eq

def box12112_26_gram1028 : Tree 12 := .close 9 0x318281323260813060828162806286528632
private theorem box12112_26_gram1028_checked : box12112_26_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1010_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1028_run (by decide +kernel)

def box12112_26_gram1010 : Tree 12 := .split 6 0x512076835063653261326032 2 8 (-95592158019745) box12112_26_gram1011 box12112_26_gram1028
private theorem box12112_26_gram1010_checked : box12112_26_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1009_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1010_run box12112_26_gram1010_left_eq box12112_26_gram1010_right_eq box12112_26_gram1011_checked box12112_26_gram1028_checked

private def box12112_26_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1009_right.bind (run row12112Orientation.signs 7 0x7563512076835063653261326032))).map Grid.toRows)
private def box12112_26_gram1029_run0 : Option (Grid 12) := box12112_26_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1029_run0_eq : (box12112_26_gram1009_right.bind (run row12112Orientation.signs 7 0x7563512076835063653261326032)) = box12112_26_gram1029_run0 := by decide +kernel

private theorem box12112_26_gram1029_run : box12112_26_gram1009_right.bind (run row12112Orientation.signs 7 0x7563512076835063653261326032) = box12112_26_gram1029_run0 :=
  box12112_26_gram1029_run0_eq

private def box12112_26_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1029_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram1029_left : Option (Grid 12) := box12112_26_gram1029_leftRows.map Grid.ofRows
private theorem box12112_26_gram1029_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1029_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram1029_left := by decide +kernel

private def box12112_26_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1029_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram1029_right : Option (Grid 12) := box12112_26_gram1029_rightRows.map Grid.ofRows
private theorem box12112_26_gram1029_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1029_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram1029_right := by decide +kernel

private def box12112_26_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1029_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_26_gram1030_run0 : Option (Grid 12) := box12112_26_gram1030_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1030_run0_eq : (box12112_26_gram1029_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_26_gram1030_run0 := by decide +kernel

private theorem box12112_26_gram1030_run : box12112_26_gram1029_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_26_gram1030_run0 :=
  box12112_26_gram1030_run0_eq

private def box12112_26_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1030_run0 0 0 2 3 (75447991247673) false).map Grid.toRows)
private def box12112_26_gram1030_left : Option (Grid 12) := box12112_26_gram1030_leftRows.map Grid.ofRows
private theorem box12112_26_gram1030_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1030_run0 0 0 2 3 (75447991247673) false = box12112_26_gram1030_left := by decide +kernel

private def box12112_26_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1030_run0 0 0 2 3 (75447991247673) true).map Grid.toRows)
private def box12112_26_gram1030_right : Option (Grid 12) := box12112_26_gram1030_rightRows.map Grid.ofRows
private theorem box12112_26_gram1030_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1030_run0 0 0 2 3 (75447991247673) true = box12112_26_gram1030_right := by decide +kernel

private def box12112_26_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1030_left.bind (run row12112Orientation.signs 13 0x8172813271327230813072837083706381628062865286326032))).map Grid.toRows)
private def box12112_26_gram1031_run0 : Option (Grid 12) := box12112_26_gram1031_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1031_run0_eq : (box12112_26_gram1030_left.bind (run row12112Orientation.signs 13 0x8172813271327230813072837083706381628062865286326032)) = box12112_26_gram1031_run0 := by decide +kernel

private theorem box12112_26_gram1031_run : box12112_26_gram1030_left.bind (run row12112Orientation.signs 13 0x8172813271327230813072837083706381628062865286326032) = box12112_26_gram1031_run0 :=
  box12112_26_gram1031_run0_eq

def box12112_26_gram1031 : Tree 12 := .close 13 0x8172813271327230813072837083706381628062865286326032
private theorem box12112_26_gram1031_checked : box12112_26_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1030_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1031_run (by decide +kernel)

private def box12112_26_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1030_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263728592717521b1207263b06342539162513292712130))).map Grid.toRows)
private def box12112_26_gram1032_run0 : Option (Grid 12) := box12112_26_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1032_run0_eq : (box12112_26_gram1030_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263728592717521b1207263b06342539162513292712130)) = box12112_26_gram1032_run0 := by decide +kernel

private theorem box12112_26_gram1032_run : box12112_26_gram1030_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263728592717521b1207263b06342539162513292712130) = box12112_26_gram1032_run0 :=
  box12112_26_gram1032_run0_eq

private def box12112_26_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1032_run0 0 0 3 6 (102649413516536) false).map Grid.toRows)
private def box12112_26_gram1032_left : Option (Grid 12) := box12112_26_gram1032_leftRows.map Grid.ofRows
private theorem box12112_26_gram1032_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1032_run0 0 0 3 6 (102649413516536) false = box12112_26_gram1032_left := by decide +kernel

private def box12112_26_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1032_run0 0 0 3 6 (102649413516536) true).map Grid.toRows)
private def box12112_26_gram1032_right : Option (Grid 12) := box12112_26_gram1032_rightRows.map Grid.ofRows
private theorem box12112_26_gram1032_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1032_run0 0 0 3 6 (102649413516536) true = box12112_26_gram1032_right := by decide +kernel

private def box12112_26_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1032_left.bind (run row12112Orientation.signs 32 0x217371b2b142b1324251b241b42154ba4296b17264514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b3724031432164304210b263b372b362403143214210b263b372b3624391403172857563b2637263b3729362439192717683b2637263b372b36293629162653261326032))).map Grid.toRows)
private def box12112_26_gram1033_run0 : Option (Grid 12) := box12112_26_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1033_run0_eq : (box12112_26_gram1032_left.bind (run row12112Orientation.signs 32 0x217371b2b142b1324251b241b42154ba4296b17264514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b3724031432164304210b263b372b362403143214210b263b372b3624391403172857563b2637263b3729362439192717683b2637263b372b36293629162653261326032)) = box12112_26_gram1033_run0 := by decide +kernel

private def box12112_26_gram1033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1033_run0.bind (run row12112Orientation.signs 28 0x217371b2b142b1324251b241b42154ba4296b17264514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b3724031))).map Grid.toRows)
private def box12112_26_gram1033_run32 : Option (Grid 12) := box12112_26_gram1033_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1033_run32_eq : (box12112_26_gram1033_run0.bind (run row12112Orientation.signs 28 0x217371b2b142b1324251b241b42154ba4296b17264514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b3724031)) = box12112_26_gram1033_run32 := by decide +kernel

private theorem box12112_26_gram1033_run : box12112_26_gram1032_left.bind (run row12112Orientation.signs 60 0x217371b2b142b1324251b241b42154ba4296b17264514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b3724031432164304210b263b372b362403143214210b263b372b3624391403172857563b2637263b3729362439192717683b2637263b372b36293629162653261326032) = box12112_26_gram1033_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x217371b2b142b1324251b241b42154ba4296b17264514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b3724031432164304210b263b372b362403143214210b263b372b3624391403172857563b2637263b3729362439192717683b2637263b372b36293629162653261326032 box12112_26_gram1033_run0_eq (box12112_26_gram1033_run32_eq)

def box12112_26_gram1033 : Tree 12 := .close 60 0x217371b2b142b1324251b241b42154ba4296b17264514251b42154ba4296b563b263b372b172b362b4324321643042304296b263b3724031432164304210b263b372b362403143214210b263b372b3624391403172857563b2637263b3729362439192717683b2637263b372b36293629162653261326032
private theorem box12112_26_gram1033_checked : box12112_26_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1032_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1033_run (by decide +kernel)

private def box12112_26_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1032_right.bind (run row12112Orientation.signs 32 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362b432403143214210b263b372b36243914031b263b372b362936243919271b2637263b372b36293629271728576837563b26372638163b372b362916265326132))).map Grid.toRows)
private def box12112_26_gram1034_run0 : Option (Grid 12) := box12112_26_gram1034_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1034_run0_eq : (box12112_26_gram1032_right.bind (run row12112Orientation.signs 32 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362b432403143214210b263b372b36243914031b263b372b362936243919271b2637263b372b36293629271728576837563b26372638163b372b362916265326132)) = box12112_26_gram1034_run0 := by decide +kernel

private def box12112_26_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1034_run0.bind (run row12112Orientation.signs 32 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362))).map Grid.toRows)
private def box12112_26_gram1034_run32 : Option (Grid 12) := box12112_26_gram1034_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1034_run32_eq : (box12112_26_gram1034_run0.bind (run row12112Orientation.signs 32 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362)) = box12112_26_gram1034_run32 := by decide +kernel

private def box12112_26_gram1034_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1034_run32.bind (run row12112Orientation.signs 10 0x108551748173754374b271b2b142b43242b14251))).map Grid.toRows)
private def box12112_26_gram1034_run64 : Option (Grid 12) := box12112_26_gram1034_run64Rows.map Grid.ofRows
private theorem box12112_26_gram1034_run64_eq : (box12112_26_gram1034_run32.bind (run row12112Orientation.signs 10 0x108551748173754374b271b2b142b43242b14251)) = box12112_26_gram1034_run64 := by decide +kernel

private theorem box12112_26_gram1034_run : box12112_26_gram1032_right.bind (run row12112Orientation.signs 74 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362b432403143214210b263b372b36243914031b263b372b362936243919271b2637263b372b36293629271728576837563b26372638163b372b362916265326132) = box12112_26_gram1034_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362b432403143214210b263b372b36243914031b263b372b362936243919271b2637263b372b36293629271728576837563b26372638163b372b362916265326132 box12112_26_gram1034_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362 box12112_26_gram1034_run32_eq (box12112_26_gram1034_run64_eq))

def box12112_26_gram1034 : Tree 12 := .close 74 0x108551748173754374b271b2b142b43242b14251b241b42174214321423054ba4296b432b132645140314321423054ba42967483b563b2638453b372b172b362b432645140314321421054bab563b263b372b362b432403143214210b263b372b36243914031b263b372b362936243919271b2637263b372b36293629271728576837563b26372638163b372b362916265326132
private theorem box12112_26_gram1034_checked : box12112_26_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1032_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1034_run (by decide +kernel)

def box12112_26_gram1032 : Tree 12 := .split 16 0xb263b372b263b372b263728592717521b1207263b06342539162513292712130 3 6 (102649413516536) box12112_26_gram1033 box12112_26_gram1034
private theorem box12112_26_gram1032_checked : box12112_26_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1030_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1032_run box12112_26_gram1032_left_eq box12112_26_gram1032_right_eq box12112_26_gram1033_checked box12112_26_gram1034_checked

def box12112_26_gram1030 : Tree 12 := .split 1 0x7285 2 3 (75447991247673) box12112_26_gram1031 box12112_26_gram1032
private theorem box12112_26_gram1030_checked : box12112_26_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1029_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1030_run box12112_26_gram1030_left_eq box12112_26_gram1030_right_eq box12112_26_gram1031_checked box12112_26_gram1032_checked

private def box12112_26_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1029_right.bind (run row12112Orientation.signs 9 0x318281323260813060828162806286528632))).map Grid.toRows)
private def box12112_26_gram1035_run0 : Option (Grid 12) := box12112_26_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1035_run0_eq : (box12112_26_gram1029_right.bind (run row12112Orientation.signs 9 0x318281323260813060828162806286528632)) = box12112_26_gram1035_run0 := by decide +kernel

private theorem box12112_26_gram1035_run : box12112_26_gram1029_right.bind (run row12112Orientation.signs 9 0x318281323260813060828162806286528632) = box12112_26_gram1035_run0 :=
  box12112_26_gram1035_run0_eq

def box12112_26_gram1035 : Tree 12 := .close 9 0x318281323260813060828162806286528632
private theorem box12112_26_gram1035_checked : box12112_26_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1029_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1035_run (by decide +kernel)

def box12112_26_gram1029 : Tree 12 := .split 7 0x7563512076835063653261326032 2 8 (-95592158019745) box12112_26_gram1030 box12112_26_gram1035
private theorem box12112_26_gram1029_checked : box12112_26_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1009_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1029_run box12112_26_gram1029_left_eq box12112_26_gram1029_right_eq box12112_26_gram1030_checked box12112_26_gram1035_checked

def box12112_26_gram1009 : Tree 12 := .split 1 0x2130 3 6 (90857651920362) box12112_26_gram1010 box12112_26_gram1029
private theorem box12112_26_gram1009_checked : box12112_26_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1005_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1009_run box12112_26_gram1009_left_eq box12112_26_gram1009_right_eq box12112_26_gram1010_checked box12112_26_gram1029_checked

def box12112_26_gram1005 : Tree 12 := .split 1 0x6582 2 3 (59526091532558) box12112_26_gram1006 box12112_26_gram1009
private theorem box12112_26_gram1005_checked : box12112_26_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1004_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1005_run box12112_26_gram1005_left_eq box12112_26_gram1005_right_eq box12112_26_gram1006_checked box12112_26_gram1009_checked

private def box12112_26_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1004_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_26_gram1036_run0 : Option (Grid 12) := box12112_26_gram1036_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1036_run0_eq : (box12112_26_gram1004_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_26_gram1036_run0 := by decide +kernel

private theorem box12112_26_gram1036_run : box12112_26_gram1004_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_26_gram1036_run0 :=
  box12112_26_gram1036_run0_eq

private def box12112_26_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1036_run0 0 0 2 3 (59526091532558) false).map Grid.toRows)
private def box12112_26_gram1036_left : Option (Grid 12) := box12112_26_gram1036_leftRows.map Grid.ofRows
private theorem box12112_26_gram1036_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1036_run0 0 0 2 3 (59526091532558) false = box12112_26_gram1036_left := by decide +kernel

private def box12112_26_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1036_run0 0 0 2 3 (59526091532558) true).map Grid.toRows)
private def box12112_26_gram1036_right : Option (Grid 12) := box12112_26_gram1036_rightRows.map Grid.ofRows
private theorem box12112_26_gram1036_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1036_run0 0 0 2 3 (59526091532558) true = box12112_26_gram1036_right := by decide +kernel

private def box12112_26_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1036_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032))).map Grid.toRows)
private def box12112_26_gram1037_run0 : Option (Grid 12) := box12112_26_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1037_run0_eq : (box12112_26_gram1036_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032)) = box12112_26_gram1037_run0 := by decide +kernel

private theorem box12112_26_gram1037_run : box12112_26_gram1036_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032) = box12112_26_gram1037_run0 :=
  box12112_26_gram1037_run0_eq

def box12112_26_gram1037 : Tree 12 := .close 7 0x6052653265825062862060826032
private theorem box12112_26_gram1037_checked : box12112_26_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1036_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1037_run (by decide +kernel)

private def box12112_26_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1036_right.bind (run row12112Orientation.signs 14 0x83218160861032102186618321838163618260828132613260322130))).map Grid.toRows)
private def box12112_26_gram1038_run0 : Option (Grid 12) := box12112_26_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1038_run0_eq : (box12112_26_gram1036_right.bind (run row12112Orientation.signs 14 0x83218160861032102186618321838163618260828132613260322130)) = box12112_26_gram1038_run0 := by decide +kernel

private theorem box12112_26_gram1038_run : box12112_26_gram1036_right.bind (run row12112Orientation.signs 14 0x83218160861032102186618321838163618260828132613260322130) = box12112_26_gram1038_run0 :=
  box12112_26_gram1038_run0_eq

def box12112_26_gram1038 : Tree 12 := .close 14 0x83218160861032102186618321838163618260828132613260322130
private theorem box12112_26_gram1038_checked : box12112_26_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1036_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1038_run (by decide +kernel)

def box12112_26_gram1036 : Tree 12 := .split 1 0x6582 2 3 (59526091532558) box12112_26_gram1037 box12112_26_gram1038
private theorem box12112_26_gram1036_checked : box12112_26_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1004_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1036_run box12112_26_gram1036_left_eq box12112_26_gram1036_right_eq box12112_26_gram1037_checked box12112_26_gram1038_checked

def box12112_26_gram1004 : Tree 12 := .split 3 0x613076838673 2 8 (-72955536047273) box12112_26_gram1005 box12112_26_gram1036
theorem box12112_26_gram1004_checked : box12112_26_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram922_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1004_run box12112_26_gram1004_left_eq box12112_26_gram1004_right_eq box12112_26_gram1005_checked box12112_26_gram1036_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
