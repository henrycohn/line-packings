module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram922_right.bind (run row12112Orientation.signs 3 0x613076838673))).map Grid.toRows)
private def box12112_27_gram1010_run0 : Option (Grid 12) := box12112_27_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1010_run0_eq : (box12112_27_gram922_right.bind (run row12112Orientation.signs 3 0x613076838673)) = box12112_27_gram1010_run0 := by decide +kernel

private theorem box12112_27_gram1010_run : box12112_27_gram922_right.bind (run row12112Orientation.signs 3 0x613076838673) = box12112_27_gram1010_run0 :=
  box12112_27_gram1010_run0_eq

private def box12112_27_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1010_run0 0 0 2 8 (-73412560012547) false).map Grid.toRows)
private def box12112_27_gram1010_left : Option (Grid 12) := box12112_27_gram1010_leftRows.map Grid.ofRows
private theorem box12112_27_gram1010_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1010_run0 0 0 2 8 (-73412560012547) false = box12112_27_gram1010_left := by decide +kernel

private def box12112_27_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1010_run0 0 0 2 8 (-73412560012547) true).map Grid.toRows)
private def box12112_27_gram1010_right : Option (Grid 12) := box12112_27_gram1010_rightRows.map Grid.ofRows
private theorem box12112_27_gram1010_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1010_run0 0 0 2 8 (-73412560012547) true = box12112_27_gram1010_right := by decide +kernel

private def box12112_27_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1010_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_27_gram1011_run0 : Option (Grid 12) := box12112_27_gram1011_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1011_run0_eq : (box12112_27_gram1010_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_27_gram1011_run0 := by decide +kernel

private theorem box12112_27_gram1011_run : box12112_27_gram1010_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_27_gram1011_run0 :=
  box12112_27_gram1011_run0_eq

private def box12112_27_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1011_run0 0 0 2 3 (60005562759987) false).map Grid.toRows)
private def box12112_27_gram1011_left : Option (Grid 12) := box12112_27_gram1011_leftRows.map Grid.ofRows
private theorem box12112_27_gram1011_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1011_run0 0 0 2 3 (60005562759987) false = box12112_27_gram1011_left := by decide +kernel

private def box12112_27_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1011_run0 0 0 2 3 (60005562759987) true).map Grid.toRows)
private def box12112_27_gram1011_right : Option (Grid 12) := box12112_27_gram1011_rightRows.map Grid.ofRows
private theorem box12112_27_gram1011_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1011_run0 0 0 2 3 (60005562759987) true = box12112_27_gram1011_right := by decide +kernel

private theorem box12112_27_gram1012_run : box12112_27_gram1011_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1011_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1011_left

private def box12112_27_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1011_left 0 0 3 6 (91191764884487) false).map Grid.toRows)
private def box12112_27_gram1012_left : Option (Grid 12) := box12112_27_gram1012_leftRows.map Grid.ofRows
private theorem box12112_27_gram1012_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1011_left 0 0 3 6 (91191764884487) false = box12112_27_gram1012_left := by decide +kernel

private def box12112_27_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1011_left 0 0 3 6 (91191764884487) true).map Grid.toRows)
private def box12112_27_gram1012_right : Option (Grid 12) := box12112_27_gram1012_rightRows.map Grid.ofRows
private theorem box12112_27_gram1012_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1011_left 0 0 3 6 (91191764884487) true = box12112_27_gram1012_right := by decide +kernel

private def box12112_27_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1012_left.bind (run row12112Orientation.signs 14 0x73207283708370638062863272858265768375638652863265326032))).map Grid.toRows)
private def box12112_27_gram1013_run0 : Option (Grid 12) := box12112_27_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1013_run0_eq : (box12112_27_gram1012_left.bind (run row12112Orientation.signs 14 0x73207283708370638062863272858265768375638652863265326032)) = box12112_27_gram1013_run0 := by decide +kernel

private theorem box12112_27_gram1013_run : box12112_27_gram1012_left.bind (run row12112Orientation.signs 14 0x73207283708370638062863272858265768375638652863265326032) = box12112_27_gram1013_run0 :=
  box12112_27_gram1013_run0_eq

def box12112_27_gram1013 : Tree 12 := .close 14 0x73207283708370638062863272858265768375638652863265326032
private theorem box12112_27_gram1013_checked : box12112_27_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1012_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1013_run (by decide +kernel)

private def box12112_27_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1012_right.bind (run row12112Orientation.signs 7 0x7382728372637285768375636532))).map Grid.toRows)
private def box12112_27_gram1014_run0 : Option (Grid 12) := box12112_27_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1014_run0_eq : (box12112_27_gram1012_right.bind (run row12112Orientation.signs 7 0x7382728372637285768375636532)) = box12112_27_gram1014_run0 := by decide +kernel

private theorem box12112_27_gram1014_run : box12112_27_gram1012_right.bind (run row12112Orientation.signs 7 0x7382728372637285768375636532) = box12112_27_gram1014_run0 :=
  box12112_27_gram1014_run0_eq

def box12112_27_gram1014 : Tree 12 := .close 7 0x7382728372637285768375636532
private theorem box12112_27_gram1014_checked : box12112_27_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1012_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1014_run (by decide +kernel)

def box12112_27_gram1012 : Tree 12 := .split 0 0x0 3 6 (91191764884487) box12112_27_gram1013 box12112_27_gram1014
private theorem box12112_27_gram1012_checked : box12112_27_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1011_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1012_run box12112_27_gram1012_left_eq box12112_27_gram1012_right_eq box12112_27_gram1013_checked box12112_27_gram1014_checked

private def box12112_27_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1011_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_27_gram1015_run0 : Option (Grid 12) := box12112_27_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1015_run0_eq : (box12112_27_gram1011_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_27_gram1015_run0 := by decide +kernel

private theorem box12112_27_gram1015_run : box12112_27_gram1011_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_27_gram1015_run0 :=
  box12112_27_gram1015_run0_eq

private def box12112_27_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1015_run0 0 0 3 6 (91191764884487) false).map Grid.toRows)
private def box12112_27_gram1015_left : Option (Grid 12) := box12112_27_gram1015_leftRows.map Grid.ofRows
private theorem box12112_27_gram1015_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1015_run0 0 0 3 6 (91191764884487) false = box12112_27_gram1015_left := by decide +kernel

private def box12112_27_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1015_run0 0 0 3 6 (91191764884487) true).map Grid.toRows)
private def box12112_27_gram1015_right : Option (Grid 12) := box12112_27_gram1015_rightRows.map Grid.ofRows
private theorem box12112_27_gram1015_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1015_run0 0 0 3 6 (91191764884487) true = box12112_27_gram1015_right := by decide +kernel

private def box12112_27_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1015_left.bind (run row12112Orientation.signs 6 0x756376835162653261326032))).map Grid.toRows)
private def box12112_27_gram1016_run0 : Option (Grid 12) := box12112_27_gram1016_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1016_run0_eq : (box12112_27_gram1015_left.bind (run row12112Orientation.signs 6 0x756376835162653261326032)) = box12112_27_gram1016_run0 := by decide +kernel

private theorem box12112_27_gram1016_run : box12112_27_gram1015_left.bind (run row12112Orientation.signs 6 0x756376835162653261326032) = box12112_27_gram1016_run0 :=
  box12112_27_gram1016_run0_eq

private def box12112_27_gram1016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1016_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram1016_left : Option (Grid 12) := box12112_27_gram1016_leftRows.map Grid.ofRows
private theorem box12112_27_gram1016_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1016_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram1016_left := by decide +kernel

private def box12112_27_gram1016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1016_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram1016_right : Option (Grid 12) := box12112_27_gram1016_rightRows.map Grid.ofRows
private theorem box12112_27_gram1016_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1016_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram1016_right := by decide +kernel

private theorem box12112_27_gram1017_run : box12112_27_gram1016_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1016_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1016_left

private def box12112_27_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1016_left 0 0 2 3 (75893301770879) false).map Grid.toRows)
private def box12112_27_gram1017_left : Option (Grid 12) := box12112_27_gram1017_leftRows.map Grid.ofRows
private theorem box12112_27_gram1017_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1016_left 0 0 2 3 (75893301770879) false = box12112_27_gram1017_left := by decide +kernel

private def box12112_27_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1016_left 0 0 2 3 (75893301770879) true).map Grid.toRows)
private def box12112_27_gram1017_right : Option (Grid 12) := box12112_27_gram1017_rightRows.map Grid.ofRows
private theorem box12112_27_gram1017_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1016_left 0 0 2 3 (75893301770879) true = box12112_27_gram1017_right := by decide +kernel

private def box12112_27_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1017_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3729271b263b372b16072857563b2637263b063653251322130))).map Grid.toRows)
private def box12112_27_gram1018_run0 : Option (Grid 12) := box12112_27_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1018_run0_eq : (box12112_27_gram1017_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3729271b263b372b16072857563b2637263b063653251322130)) = box12112_27_gram1018_run0 := by decide +kernel

private theorem box12112_27_gram1018_run : box12112_27_gram1017_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3729271b263b372b16072857563b2637263b063653251322130) = box12112_27_gram1018_run0 :=
  box12112_27_gram1018_run0_eq

private def box12112_27_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1018_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram1018_left : Option (Grid 12) := box12112_27_gram1018_leftRows.map Grid.ofRows
private theorem box12112_27_gram1018_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1018_run0 0 0 3 6 (79414942789378) false = box12112_27_gram1018_left := by decide +kernel

private def box12112_27_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1018_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram1018_right : Option (Grid 12) := box12112_27_gram1018_rightRows.map Grid.ofRows
private theorem box12112_27_gram1018_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1018_run0 0 0 3 6 (79414942789378) true = box12112_27_gram1018_right := by decide +kernel

private def box12112_27_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1018_left.bind (run row12112Orientation.signs 30 0xb142b432b13243214296b372439164819386928684658632813286738173b263b372763271327283b263726372857683756381639362916265326132))).map Grid.toRows)
private def box12112_27_gram1019_run0 : Option (Grid 12) := box12112_27_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1019_run0_eq : (box12112_27_gram1018_left.bind (run row12112Orientation.signs 30 0xb142b432b13243214296b372439164819386928684658632813286738173b263b372763271327283b263726372857683756381639362916265326132)) = box12112_27_gram1019_run0 := by decide +kernel

private theorem box12112_27_gram1019_run : box12112_27_gram1018_left.bind (run row12112Orientation.signs 30 0xb142b432b13243214296b372439164819386928684658632813286738173b263b372763271327283b263726372857683756381639362916265326132) = box12112_27_gram1019_run0 :=
  box12112_27_gram1019_run0_eq

def box12112_27_gram1019 : Tree 12 := .close 30 0xb142b432b13243214296b372439164819386928684658632813286738173b263b372763271327283b263726372857683756381639362916265326132
private theorem box12112_27_gram1019_checked : box12112_27_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1018_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1019_run (by decide +kernel)

private def box12112_27_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1018_right.bind (run row12112Orientation.signs 32 0xb142b43243514251213051ba5496b586958653863286a1865186a8b5b873b863b563a6b2638253826182b372b172b3628632b13281324391a2b893b6a8b5b873867382738173b563b263b3729372b362763271327283b2637263b3727285a265a19476837563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_27_gram1020_run0 : Option (Grid 12) := box12112_27_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1020_run0_eq : (box12112_27_gram1018_right.bind (run row12112Orientation.signs 32 0xb142b43243514251213051ba5496b586958653863286a1865186a8b5b873b863b563a6b2638253826182b372b172b3628632b13281324391a2b893b6a8b5b873867382738173b563b263b3729372b362763271327283b2637263b3727285a265a19476837563b2637263b372b362916265326132)) = box12112_27_gram1020_run0 := by decide +kernel

private def box12112_27_gram1020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1020_run0.bind (run row12112Orientation.signs 26 0xb142b43243514251213051ba5496b586958653863286a1865186a8b5b873b863b563a6b2638253826182b372b172b3628632b132))).map Grid.toRows)
private def box12112_27_gram1020_run32 : Option (Grid 12) := box12112_27_gram1020_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1020_run32_eq : (box12112_27_gram1020_run0.bind (run row12112Orientation.signs 26 0xb142b43243514251213051ba5496b586958653863286a1865186a8b5b873b863b563a6b2638253826182b372b172b3628632b132)) = box12112_27_gram1020_run32 := by decide +kernel

private theorem box12112_27_gram1020_run : box12112_27_gram1018_right.bind (run row12112Orientation.signs 58 0xb142b43243514251213051ba5496b586958653863286a1865186a8b5b873b863b563a6b2638253826182b372b172b3628632b13281324391a2b893b6a8b5b873867382738173b563b263b3729372b362763271327283b2637263b3727285a265a19476837563b2637263b372b362916265326132) = box12112_27_gram1020_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb142b43243514251213051ba5496b586958653863286a1865186a8b5b873b863b563a6b2638253826182b372b172b3628632b13281324391a2b893b6a8b5b873867382738173b563b263b3729372b362763271327283b2637263b3727285a265a19476837563b2637263b372b362916265326132 box12112_27_gram1020_run0_eq (box12112_27_gram1020_run32_eq)

def box12112_27_gram1020 : Tree 12 := .close 58 0xb142b43243514251213051ba5496b586958653863286a1865186a8b5b873b863b563a6b2638253826182b372b172b3628632b13281324391a2b893b6a8b5b873867382738173b563b263b3729372b362763271327283b2637263b3727285a265a19476837563b2637263b372b362916265326132
private theorem box12112_27_gram1020_checked : box12112_27_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1018_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1020_run (by decide +kernel)

def box12112_27_gram1018 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b3729271b263b372b16072857563b2637263b063653251322130 3 6 (79414942789378) box12112_27_gram1019 box12112_27_gram1020
private theorem box12112_27_gram1018_checked : box12112_27_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1017_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1018_run box12112_27_gram1018_left_eq box12112_27_gram1018_right_eq box12112_27_gram1019_checked box12112_27_gram1020_checked

private def box12112_27_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1017_right.bind (run row12112Orientation.signs 9 0x9271b16072857263b0634253513260322130))).map Grid.toRows)
private def box12112_27_gram1021_run0 : Option (Grid 12) := box12112_27_gram1021_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1021_run0_eq : (box12112_27_gram1017_right.bind (run row12112Orientation.signs 9 0x9271b16072857263b0634253513260322130)) = box12112_27_gram1021_run0 := by decide +kernel

private theorem box12112_27_gram1021_run : box12112_27_gram1017_right.bind (run row12112Orientation.signs 9 0x9271b16072857263b0634253513260322130) = box12112_27_gram1021_run0 :=
  box12112_27_gram1021_run0_eq

private def box12112_27_gram1021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1021_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram1021_left : Option (Grid 12) := box12112_27_gram1021_leftRows.map Grid.ofRows
private theorem box12112_27_gram1021_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1021_run0 0 0 3 6 (79414942789378) false = box12112_27_gram1021_left := by decide +kernel

private def box12112_27_gram1021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1021_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram1021_right : Option (Grid 12) := box12112_27_gram1021_rightRows.map Grid.ofRows
private theorem box12112_27_gram1021_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1021_run0 0 0 3 6 (79414942789378) true = box12112_27_gram1021_right := by decide +kernel

private def box12112_27_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1021_left.bind (run row12112Orientation.signs 12 0x439140314210936243919271752172637683936291626132))).map Grid.toRows)
private def box12112_27_gram1022_run0 : Option (Grid 12) := box12112_27_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1022_run0_eq : (box12112_27_gram1021_left.bind (run row12112Orientation.signs 12 0x439140314210936243919271752172637683936291626132)) = box12112_27_gram1022_run0 := by decide +kernel

private theorem box12112_27_gram1022_run : box12112_27_gram1021_left.bind (run row12112Orientation.signs 12 0x439140314210936243919271752172637683936291626132) = box12112_27_gram1022_run0 :=
  box12112_27_gram1022_run0_eq

private def box12112_27_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1022_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram1022_left : Option (Grid 12) := box12112_27_gram1022_leftRows.map Grid.ofRows
private theorem box12112_27_gram1022_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1022_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram1022_left := by decide +kernel

private def box12112_27_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1022_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram1022_right : Option (Grid 12) := box12112_27_gram1022_rightRows.map Grid.ofRows
private theorem box12112_27_gram1022_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1022_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram1022_right := by decide +kernel

private def box12112_27_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1022_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285b26375217283))).map Grid.toRows)
private def box12112_27_gram1023_run0 : Option (Grid 12) := box12112_27_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1023_run0_eq : (box12112_27_gram1022_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285b26375217283)) = box12112_27_gram1023_run0 := by decide +kernel

private theorem box12112_27_gram1023_run : box12112_27_gram1022_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285b26375217283) = box12112_27_gram1023_run0 :=
  box12112_27_gram1023_run0_eq

private def box12112_27_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1023_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram1023_left : Option (Grid 12) := box12112_27_gram1023_leftRows.map Grid.ofRows
private theorem box12112_27_gram1023_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1023_run0 0 0 2 3 (83837171276325) false = box12112_27_gram1023_left := by decide +kernel

private def box12112_27_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1023_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram1023_right : Option (Grid 12) := box12112_27_gram1023_rightRows.map Grid.ofRows
private theorem box12112_27_gram1023_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1023_run0 0 0 2 3 (83837171276325) true = box12112_27_gram1023_right := by decide +kernel

private def box12112_27_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1023_left.bind (run row12112Orientation.signs 32 0xb172b142b4324251b241b4214321423054ba4296b563b263b372b172b4324031432164304210b263b372403143217285b263b3724391752142107183b2637263b3729162815265328132513260322130))).map Grid.toRows)
private def box12112_27_gram1024_run0 : Option (Grid 12) := box12112_27_gram1024_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1024_run0_eq : (box12112_27_gram1023_left.bind (run row12112Orientation.signs 32 0xb172b142b4324251b241b4214321423054ba4296b563b263b372b172b4324031432164304210b263b372403143217285b263b3724391752142107183b2637263b3729162815265328132513260322130)) = box12112_27_gram1024_run0 := by decide +kernel

private def box12112_27_gram1024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1024_run0.bind (run row12112Orientation.signs 8 0xb172b142b4324251b241b42143214230))).map Grid.toRows)
private def box12112_27_gram1024_run32 : Option (Grid 12) := box12112_27_gram1024_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1024_run32_eq : (box12112_27_gram1024_run0.bind (run row12112Orientation.signs 8 0xb172b142b4324251b241b42143214230)) = box12112_27_gram1024_run32 := by decide +kernel

private theorem box12112_27_gram1024_run : box12112_27_gram1023_left.bind (run row12112Orientation.signs 40 0xb172b142b4324251b241b4214321423054ba4296b563b263b372b172b4324031432164304210b263b372403143217285b263b3724391752142107183b2637263b3729162815265328132513260322130) = box12112_27_gram1024_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb172b142b4324251b241b4214321423054ba4296b563b263b372b172b4324031432164304210b263b372403143217285b263b3724391752142107183b2637263b3729162815265328132513260322130 box12112_27_gram1024_run0_eq (box12112_27_gram1024_run32_eq)

def box12112_27_gram1024 : Tree 12 := .close 40 0xb172b142b4324251b241b4214321423054ba4296b563b263b372b172b4324031432164304210b263b372403143217285b263b3724391752142107183b2637263b3729162815265328132513260322130
private theorem box12112_27_gram1024_checked : box12112_27_gram1024.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1023_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1024_run (by decide +kernel)

private def box12112_27_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1023_right.bind (run row12112Orientation.signs 27 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b3729362513260322130))).map Grid.toRows)
private def box12112_27_gram1025_run0 : Option (Grid 12) := box12112_27_gram1025_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1025_run0_eq : (box12112_27_gram1023_right.bind (run row12112Orientation.signs 27 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b3729362513260322130)) = box12112_27_gram1025_run0 := by decide +kernel

private theorem box12112_27_gram1025_run : box12112_27_gram1023_right.bind (run row12112Orientation.signs 27 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b3729362513260322130) = box12112_27_gram1025_run0 :=
  box12112_27_gram1025_run0_eq

def box12112_27_gram1025 : Tree 12 := .close 27 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b3729362513260322130
private theorem box12112_27_gram1025_checked : box12112_27_gram1025.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1023_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1025_run (by decide +kernel)

def box12112_27_gram1023 : Tree 12 := .split 8 0xb263b372b263b3727285b26375217283 2 3 (83837171276325) box12112_27_gram1024 box12112_27_gram1025
private theorem box12112_27_gram1023_checked : box12112_27_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1022_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1023_run box12112_27_gram1023_left_eq box12112_27_gram1023_right_eq box12112_27_gram1024_checked box12112_27_gram1025_checked

private def box12112_27_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1022_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b38772854285b863))).map Grid.toRows)
private def box12112_27_gram1026_run0 : Option (Grid 12) := box12112_27_gram1026_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1026_run0_eq : (box12112_27_gram1022_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b38772854285b863)) = box12112_27_gram1026_run0 := by decide +kernel

private theorem box12112_27_gram1026_run : box12112_27_gram1022_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b38772854285b863) = box12112_27_gram1026_run0 :=
  box12112_27_gram1026_run0_eq

private def box12112_27_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1026_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram1026_left : Option (Grid 12) := box12112_27_gram1026_leftRows.map Grid.ofRows
private theorem box12112_27_gram1026_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1026_run0 0 0 2 3 (83837171276325) false = box12112_27_gram1026_left := by decide +kernel

private def box12112_27_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1026_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram1026_right : Option (Grid 12) := box12112_27_gram1026_rightRows.map Grid.ofRows
private theorem box12112_27_gram1026_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1026_run0 0 0 2 3 (83837171276325) true = box12112_27_gram1026_right := by decide +kernel

private def box12112_27_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1026_left.bind (run row12112Orientation.signs 24 0x42b3b483b2634263845343b2b872b37243216430423042107283b863b263726363825382b37286526532403143212130))).map Grid.toRows)
private def box12112_27_gram1027_run0 : Option (Grid 12) := box12112_27_gram1027_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1027_run0_eq : (box12112_27_gram1026_left.bind (run row12112Orientation.signs 24 0x42b3b483b2634263845343b2b872b37243216430423042107283b863b263726363825382b37286526532403143212130)) = box12112_27_gram1027_run0 := by decide +kernel

private theorem box12112_27_gram1027_run : box12112_27_gram1026_left.bind (run row12112Orientation.signs 24 0x42b3b483b2634263845343b2b872b37243216430423042107283b863b263726363825382b37286526532403143212130) = box12112_27_gram1027_run0 :=
  box12112_27_gram1027_run0_eq

def box12112_27_gram1027 : Tree 12 := .close 24 0x42b3b483b2634263845343b2b872b37243216430423042107283b863b263726363825382b37286526532403143212130
private theorem box12112_27_gram1027_checked : box12112_27_gram1027.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1026_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1027_run (by decide +kernel)

private def box12112_27_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1026_right.bind (run row12112Orientation.signs 32 0xb172b142b4324261643042306194b26342634063b372b1724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372936261325132603275212130))).map Grid.toRows)
private def box12112_27_gram1028_run0 : Option (Grid 12) := box12112_27_gram1028_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1028_run0_eq : (box12112_27_gram1026_right.bind (run row12112Orientation.signs 32 0xb172b142b4324261643042306194b26342634063b372b1724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372936261325132603275212130)) = box12112_27_gram1028_run0 := by decide +kernel

private def box12112_27_gram1028_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1028_run0.bind (run row12112Orientation.signs 6 0xb172b142b432426164304230))).map Grid.toRows)
private def box12112_27_gram1028_run32 : Option (Grid 12) := box12112_27_gram1028_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1028_run32_eq : (box12112_27_gram1028_run0.bind (run row12112Orientation.signs 6 0xb172b142b432426164304230)) = box12112_27_gram1028_run32 := by decide +kernel

private theorem box12112_27_gram1028_run : box12112_27_gram1026_right.bind (run row12112Orientation.signs 38 0xb172b142b4324261643042306194b26342634063b372b1724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372936261325132603275212130) = box12112_27_gram1028_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb172b142b4324261643042306194b26342634063b372b1724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372936261325132603275212130 box12112_27_gram1028_run0_eq (box12112_27_gram1028_run32_eq)

def box12112_27_gram1028 : Tree 12 := .close 38 0xb172b142b4324261643042306194b26342634063b372b1724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372936261325132603275212130
private theorem box12112_27_gram1028_checked : box12112_27_gram1028.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1026_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1028_run (by decide +kernel)

def box12112_27_gram1026 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b38772854285b863 2 3 (83837171276325) box12112_27_gram1027 box12112_27_gram1028
private theorem box12112_27_gram1026_checked : box12112_27_gram1026.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1022_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1026_run box12112_27_gram1026_left_eq box12112_27_gram1026_right_eq box12112_27_gram1027_checked box12112_27_gram1028_checked

def box12112_27_gram1022 : Tree 12 := .split 12 0x439140314210936243919271752172637683936291626132 2 8 (-107299416468304) box12112_27_gram1023 box12112_27_gram1026
private theorem box12112_27_gram1022_checked : box12112_27_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1021_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1022_run box12112_27_gram1022_left_eq box12112_27_gram1022_right_eq box12112_27_gram1023_checked box12112_27_gram1026_checked

private def box12112_27_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1021_right.bind (run row12112Orientation.signs 20 0xb263b3724210b263b3724031b263b372439193629271752172857563b26372637683916261326032))).map Grid.toRows)
private def box12112_27_gram1029_run0 : Option (Grid 12) := box12112_27_gram1029_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1029_run0_eq : (box12112_27_gram1021_right.bind (run row12112Orientation.signs 20 0xb263b3724210b263b3724031b263b372439193629271752172857563b26372637683916261326032)) = box12112_27_gram1029_run0 := by decide +kernel

private theorem box12112_27_gram1029_run : box12112_27_gram1021_right.bind (run row12112Orientation.signs 20 0xb263b3724210b263b3724031b263b372439193629271752172857563b26372637683916261326032) = box12112_27_gram1029_run0 :=
  box12112_27_gram1029_run0_eq

private def box12112_27_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1029_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram1029_left : Option (Grid 12) := box12112_27_gram1029_leftRows.map Grid.ofRows
private theorem box12112_27_gram1029_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1029_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram1029_left := by decide +kernel

private def box12112_27_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1029_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram1029_right : Option (Grid 12) := box12112_27_gram1029_rightRows.map Grid.ofRows
private theorem box12112_27_gram1029_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1029_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram1029_right := by decide +kernel

private def box12112_27_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1029_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_27_gram1030_run0 : Option (Grid 12) := box12112_27_gram1030_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1030_run0_eq : (box12112_27_gram1029_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3727285)) = box12112_27_gram1030_run0 := by decide +kernel

private theorem box12112_27_gram1030_run : box12112_27_gram1029_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b3727285) = box12112_27_gram1030_run0 :=
  box12112_27_gram1030_run0_eq

private def box12112_27_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1030_run0 0 0 2 3 (83837171276325) false).map Grid.toRows)
private def box12112_27_gram1030_left : Option (Grid 12) := box12112_27_gram1030_leftRows.map Grid.ofRows
private theorem box12112_27_gram1030_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1030_run0 0 0 2 3 (83837171276325) false = box12112_27_gram1030_left := by decide +kernel

private def box12112_27_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1030_run0 0 0 2 3 (83837171276325) true).map Grid.toRows)
private def box12112_27_gram1030_right : Option (Grid 12) := box12112_27_gram1030_rightRows.map Grid.ofRows
private theorem box12112_27_gram1030_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1030_run0 0 0 2 3 (83837171276325) true = box12112_27_gram1030_right := by decide +kernel

private def box12112_27_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1030_left.bind (run row12112Orientation.signs 28 0xb172b142b1324251b241b42154ba4296b563b263b372b172b43243216430423042107183b26372638163b372815251326032403143212130))).map Grid.toRows)
private def box12112_27_gram1031_run0 : Option (Grid 12) := box12112_27_gram1031_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1031_run0_eq : (box12112_27_gram1030_left.bind (run row12112Orientation.signs 28 0xb172b142b1324251b241b42154ba4296b563b263b372b172b43243216430423042107183b26372638163b372815251326032403143212130)) = box12112_27_gram1031_run0 := by decide +kernel

private theorem box12112_27_gram1031_run : box12112_27_gram1030_left.bind (run row12112Orientation.signs 28 0xb172b142b1324251b241b42154ba4296b563b263b372b172b43243216430423042107183b26372638163b372815251326032403143212130) = box12112_27_gram1031_run0 :=
  box12112_27_gram1031_run0_eq

def box12112_27_gram1031 : Tree 12 := .close 28 0xb172b142b1324251b241b42154ba4296b563b263b372b172b43243216430423042107183b26372638163b372815251326032403143212130
private theorem box12112_27_gram1031_checked : box12112_27_gram1031.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1030_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1031_run (by decide +kernel)

private def box12112_27_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1030_right.bind (run row12112Orientation.signs 24 0x71b2b142b432b241b4214321423042964063b172b432403143216430423042107283b2634253b3726032403143212130))).map Grid.toRows)
private def box12112_27_gram1032_run0 : Option (Grid 12) := box12112_27_gram1032_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1032_run0_eq : (box12112_27_gram1030_right.bind (run row12112Orientation.signs 24 0x71b2b142b432b241b4214321423042964063b172b432403143216430423042107283b2634253b3726032403143212130)) = box12112_27_gram1032_run0 := by decide +kernel

private theorem box12112_27_gram1032_run : box12112_27_gram1030_right.bind (run row12112Orientation.signs 24 0x71b2b142b432b241b4214321423042964063b172b432403143216430423042107283b2634253b3726032403143212130) = box12112_27_gram1032_run0 :=
  box12112_27_gram1032_run0_eq

def box12112_27_gram1032 : Tree 12 := .close 24 0x71b2b142b432b241b4214321423042964063b172b432403143216430423042107283b2634253b3726032403143212130
private theorem box12112_27_gram1032_checked : box12112_27_gram1032.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1030_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1032_run (by decide +kernel)

def box12112_27_gram1030 : Tree 12 := .split 9 0xb263b372b263b372b263b372b263b3727285 2 3 (83837171276325) box12112_27_gram1031 box12112_27_gram1032
private theorem box12112_27_gram1030_checked : box12112_27_gram1030.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1029_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1030_run box12112_27_gram1030_left_eq box12112_27_gram1030_right_eq box12112_27_gram1031_checked box12112_27_gram1032_checked

private def box12112_27_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1029_right.bind (run row12112Orientation.signs 30 0xb172b142b432b241b4214230b2634263b372b1724031432142304296b263b372b43240314321643042304210b263b3724031432172854285b263b372))).map Grid.toRows)
private def box12112_27_gram1033_run0 : Option (Grid 12) := box12112_27_gram1033_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1033_run0_eq : (box12112_27_gram1029_right.bind (run row12112Orientation.signs 30 0xb172b142b432b241b4214230b2634263b372b1724031432142304296b263b372b43240314321643042304210b263b3724031432172854285b263b372)) = box12112_27_gram1033_run0 := by decide +kernel

private theorem box12112_27_gram1033_run : box12112_27_gram1029_right.bind (run row12112Orientation.signs 30 0xb172b142b432b241b4214230b2634263b372b1724031432142304296b263b372b43240314321643042304210b263b3724031432172854285b263b372) = box12112_27_gram1033_run0 :=
  box12112_27_gram1033_run0_eq

def box12112_27_gram1033 : Tree 12 := .close 30 0xb172b142b432b241b4214230b2634263b372b1724031432142304296b263b372b43240314321643042304210b263b3724031432172854285b263b372
private theorem box12112_27_gram1033_checked : box12112_27_gram1033.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1029_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1033_run (by decide +kernel)

def box12112_27_gram1029 : Tree 12 := .split 20 0xb263b3724210b263b3724031b263b372439193629271752172857563b26372637683916261326032 2 8 (-107299416468304) box12112_27_gram1030 box12112_27_gram1033
private theorem box12112_27_gram1029_checked : box12112_27_gram1029.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1021_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1029_run box12112_27_gram1029_left_eq box12112_27_gram1029_right_eq box12112_27_gram1030_checked box12112_27_gram1033_checked

def box12112_27_gram1021 : Tree 12 := .split 9 0x9271b16072857263b0634253513260322130 3 6 (79414942789378) box12112_27_gram1022 box12112_27_gram1029
private theorem box12112_27_gram1021_checked : box12112_27_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1017_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1021_run box12112_27_gram1021_left_eq box12112_27_gram1021_right_eq box12112_27_gram1022_checked box12112_27_gram1029_checked

def box12112_27_gram1017 : Tree 12 := .split 0 0x0 2 3 (75893301770879) box12112_27_gram1018 box12112_27_gram1021
private theorem box12112_27_gram1017_checked : box12112_27_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1016_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1017_run box12112_27_gram1017_left_eq box12112_27_gram1017_right_eq box12112_27_gram1018_checked box12112_27_gram1021_checked

private def box12112_27_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1016_right.bind (run row12112Orientation.signs 14 0x32103287728321837280723081307285708370638162806286528632))).map Grid.toRows)
private def box12112_27_gram1034_run0 : Option (Grid 12) := box12112_27_gram1034_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1034_run0_eq : (box12112_27_gram1016_right.bind (run row12112Orientation.signs 14 0x32103287728321837280723081307285708370638162806286528632)) = box12112_27_gram1034_run0 := by decide +kernel

private theorem box12112_27_gram1034_run : box12112_27_gram1016_right.bind (run row12112Orientation.signs 14 0x32103287728321837280723081307285708370638162806286528632) = box12112_27_gram1034_run0 :=
  box12112_27_gram1034_run0_eq

def box12112_27_gram1034 : Tree 12 := .close 14 0x32103287728321837280723081307285708370638162806286528632
private theorem box12112_27_gram1034_checked : box12112_27_gram1034.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1016_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1034_run (by decide +kernel)

def box12112_27_gram1016 : Tree 12 := .split 6 0x756376835162653261326032 2 8 (-96003797649718) box12112_27_gram1017 box12112_27_gram1034
private theorem box12112_27_gram1016_checked : box12112_27_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1015_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1016_run box12112_27_gram1016_left_eq box12112_27_gram1016_right_eq box12112_27_gram1017_checked box12112_27_gram1034_checked

private def box12112_27_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1015_right.bind (run row12112Orientation.signs 6 0x512076837563506365326032))).map Grid.toRows)
private def box12112_27_gram1035_run0 : Option (Grid 12) := box12112_27_gram1035_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1035_run0_eq : (box12112_27_gram1015_right.bind (run row12112Orientation.signs 6 0x512076837563506365326032)) = box12112_27_gram1035_run0 := by decide +kernel

private theorem box12112_27_gram1035_run : box12112_27_gram1015_right.bind (run row12112Orientation.signs 6 0x512076837563506365326032) = box12112_27_gram1035_run0 :=
  box12112_27_gram1035_run0_eq

private def box12112_27_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1035_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram1035_left : Option (Grid 12) := box12112_27_gram1035_leftRows.map Grid.ofRows
private theorem box12112_27_gram1035_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1035_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram1035_left := by decide +kernel

private def box12112_27_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1035_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram1035_right : Option (Grid 12) := box12112_27_gram1035_rightRows.map Grid.ofRows
private theorem box12112_27_gram1035_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1035_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram1035_right := by decide +kernel

private theorem box12112_27_gram1036_run : box12112_27_gram1035_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1035_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1035_left

private def box12112_27_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1035_left 0 0 2 3 (75893301770879) false).map Grid.toRows)
private def box12112_27_gram1036_left : Option (Grid 12) := box12112_27_gram1036_leftRows.map Grid.ofRows
private theorem box12112_27_gram1036_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1035_left 0 0 2 3 (75893301770879) false = box12112_27_gram1036_left := by decide +kernel

private def box12112_27_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1035_left 0 0 2 3 (75893301770879) true).map Grid.toRows)
private def box12112_27_gram1036_right : Option (Grid 12) := box12112_27_gram1036_rightRows.map Grid.ofRows
private theorem box12112_27_gram1036_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1035_left 0 0 2 3 (75893301770879) true = box12112_27_gram1036_right := by decide +kernel

private def box12112_27_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1036_left.bind (run row12112Orientation.signs 15 0x218381737132728381307285756372638162806286528632653261326032))).map Grid.toRows)
private def box12112_27_gram1037_run0 : Option (Grid 12) := box12112_27_gram1037_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1037_run0_eq : (box12112_27_gram1036_left.bind (run row12112Orientation.signs 15 0x218381737132728381307285756372638162806286528632653261326032)) = box12112_27_gram1037_run0 := by decide +kernel

private theorem box12112_27_gram1037_run : box12112_27_gram1036_left.bind (run row12112Orientation.signs 15 0x218381737132728381307285756372638162806286528632653261326032) = box12112_27_gram1037_run0 :=
  box12112_27_gram1037_run0_eq

def box12112_27_gram1037 : Tree 12 := .close 15 0x218381737132728381307285756372638162806286528632653261326032
private theorem box12112_27_gram1037_checked : box12112_27_gram1037.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1036_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1037_run (by decide +kernel)

private def box12112_27_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1036_right.bind (run row12112Orientation.signs 8 0x9271b12072857263b063425351322130))).map Grid.toRows)
private def box12112_27_gram1038_run0 : Option (Grid 12) := box12112_27_gram1038_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1038_run0_eq : (box12112_27_gram1036_right.bind (run row12112Orientation.signs 8 0x9271b12072857263b063425351322130)) = box12112_27_gram1038_run0 := by decide +kernel

private theorem box12112_27_gram1038_run : box12112_27_gram1036_right.bind (run row12112Orientation.signs 8 0x9271b12072857263b063425351322130) = box12112_27_gram1038_run0 :=
  box12112_27_gram1038_run0_eq

private def box12112_27_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1038_run0 0 0 3 6 (102968586979595) false).map Grid.toRows)
private def box12112_27_gram1038_left : Option (Grid 12) := box12112_27_gram1038_leftRows.map Grid.ofRows
private theorem box12112_27_gram1038_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1038_run0 0 0 3 6 (102968586979595) false = box12112_27_gram1038_left := by decide +kernel

private def box12112_27_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1038_run0 0 0 3 6 (102968586979595) true).map Grid.toRows)
private def box12112_27_gram1038_right : Option (Grid 12) := box12112_27_gram1038_rightRows.map Grid.ofRows
private theorem box12112_27_gram1038_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1038_run0 0 0 3 6 (102968586979595) true = box12112_27_gram1038_right := by decide +kernel

private def box12112_27_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1038_left.bind (run row12112Orientation.signs 32 0xb2414296b172b241b42164304296b17240314321643042304296b263b372b362b43240314321643042304296b263b372b3624031432164304210b263b372b362403143214210b263b37243914031b263b372b36293624391927172857563b2637263936292717683916261326032))).map Grid.toRows)
private def box12112_27_gram1039_run0 : Option (Grid 12) := box12112_27_gram1039_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1039_run0_eq : (box12112_27_gram1038_left.bind (run row12112Orientation.signs 32 0xb2414296b172b241b42164304296b17240314321643042304296b263b372b362b43240314321643042304296b263b372b3624031432164304210b263b372b362403143214210b263b37243914031b263b372b36293624391927172857563b2637263936292717683916261326032)) = box12112_27_gram1039_run0 := by decide +kernel

private def box12112_27_gram1039_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1039_run0.bind (run row12112Orientation.signs 23 0xb2414296b172b241b42164304296b17240314321643042304296b263b372b362b43240314321643042304296b263))).map Grid.toRows)
private def box12112_27_gram1039_run32 : Option (Grid 12) := box12112_27_gram1039_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1039_run32_eq : (box12112_27_gram1039_run0.bind (run row12112Orientation.signs 23 0xb2414296b172b241b42164304296b17240314321643042304296b263b372b362b43240314321643042304296b263)) = box12112_27_gram1039_run32 := by decide +kernel

private theorem box12112_27_gram1039_run : box12112_27_gram1038_left.bind (run row12112Orientation.signs 55 0xb2414296b172b241b42164304296b17240314321643042304296b263b372b362b43240314321643042304296b263b372b3624031432164304210b263b372b362403143214210b263b37243914031b263b372b36293624391927172857563b2637263936292717683916261326032) = box12112_27_gram1039_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb2414296b172b241b42164304296b17240314321643042304296b263b372b362b43240314321643042304296b263b372b3624031432164304210b263b372b362403143214210b263b37243914031b263b372b36293624391927172857563b2637263936292717683916261326032 box12112_27_gram1039_run0_eq (box12112_27_gram1039_run32_eq)

def box12112_27_gram1039 : Tree 12 := .close 55 0xb2414296b172b241b42164304296b17240314321643042304296b263b372b362b43240314321643042304296b263b372b3624031432164304210b263b372b362403143214210b263b37243914031b263b372b36293624391927172857563b2637263936292717683916261326032
private theorem box12112_27_gram1039_checked : box12112_27_gram1039.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1038_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1039_run (by decide +kernel)

private def box12112_27_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1038_right.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b362b263b3724210b263b372b36240318673b2637263b3724391728576837563b263726393629162653261326032))).map Grid.toRows)
private def box12112_27_gram1040_run0 : Option (Grid 12) := box12112_27_gram1040_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1040_run0_eq : (box12112_27_gram1038_right.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b362b263b3724210b263b372b36240318673b2637263b3724391728576837563b263726393629162653261326032)) = box12112_27_gram1040_run0 := by decide +kernel

private theorem box12112_27_gram1040_run : box12112_27_gram1038_right.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b362b263b3724210b263b372b36240318673b2637263b3724391728576837563b263726393629162653261326032) = box12112_27_gram1040_run0 :=
  box12112_27_gram1040_run0_eq

private def box12112_27_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1040_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram1040_left : Option (Grid 12) := box12112_27_gram1040_leftRows.map Grid.ofRows
private theorem box12112_27_gram1040_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1040_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram1040_left := by decide +kernel

private def box12112_27_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1040_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram1040_right : Option (Grid 12) := box12112_27_gram1040_rightRows.map Grid.ofRows
private theorem box12112_27_gram1040_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1040_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram1040_right := by decide +kernel

private def box12112_27_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1040_left.bind (run row12112Orientation.signs 32 0xb2414296b172643242b14251b4214321423054ba4296b263b582b372b172b432b132645140314321421054bab263b582b372b362b432403143214210b873b263b372b3624391403193b6b263b372b36293624391927193b67285b263b372b362))).map Grid.toRows)
private def box12112_27_gram1041_run0 : Option (Grid 12) := box12112_27_gram1041_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1041_run0_eq : (box12112_27_gram1040_left.bind (run row12112Orientation.signs 32 0xb2414296b172643242b14251b4214321423054ba4296b263b582b372b172b432b132645140314321421054bab263b582b372b362b432403143214210b873b263b372b3624391403193b6b263b372b36293624391927193b67285b263b372b362)) = box12112_27_gram1041_run0 := by decide +kernel

private def box12112_27_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1041_run0.bind (run row12112Orientation.signs 16 0xb2414296b172643242b14251b4214321423054ba4296b263b582b372b172b432))).map Grid.toRows)
private def box12112_27_gram1041_run32 : Option (Grid 12) := box12112_27_gram1041_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1041_run32_eq : (box12112_27_gram1041_run0.bind (run row12112Orientation.signs 16 0xb2414296b172643242b14251b4214321423054ba4296b263b582b372b172b432)) = box12112_27_gram1041_run32 := by decide +kernel

private theorem box12112_27_gram1041_run : box12112_27_gram1040_left.bind (run row12112Orientation.signs 48 0xb2414296b172643242b14251b4214321423054ba4296b263b582b372b172b432b132645140314321421054bab263b582b372b362b432403143214210b873b263b372b3624391403193b6b263b372b36293624391927193b67285b263b372b362) = box12112_27_gram1041_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb2414296b172643242b14251b4214321423054ba4296b263b582b372b172b432b132645140314321421054bab263b582b372b362b432403143214210b873b263b372b3624391403193b6b263b372b36293624391927193b67285b263b372b362 box12112_27_gram1041_run0_eq (box12112_27_gram1041_run32_eq)

def box12112_27_gram1041 : Tree 12 := .close 48 0xb2414296b172643242b14251b4214321423054ba4296b263b582b372b172b432b132645140314321421054bab263b582b372b362b432403143214210b873b263b372b3624391403193b6b263b372b36293624391927193b67285b263b372b362
private theorem box12112_27_gram1041_checked : box12112_27_gram1041.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1040_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1041_run (by decide +kernel)

private def box12112_27_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1040_right.bind (run row12112Orientation.signs 30 0xb1a5a1b4a154b172b142b43242b143514251b42154bab2635182b372b172b432b13242514321813072854285b563b2635182b372b362816280628632))).map Grid.toRows)
private def box12112_27_gram1042_run0 : Option (Grid 12) := box12112_27_gram1042_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1042_run0_eq : (box12112_27_gram1040_right.bind (run row12112Orientation.signs 30 0xb1a5a1b4a154b172b142b43242b143514251b42154bab2635182b372b172b432b13242514321813072854285b563b2635182b372b362816280628632)) = box12112_27_gram1042_run0 := by decide +kernel

private theorem box12112_27_gram1042_run : box12112_27_gram1040_right.bind (run row12112Orientation.signs 30 0xb1a5a1b4a154b172b142b43242b143514251b42154bab2635182b372b172b432b13242514321813072854285b563b2635182b372b362816280628632) = box12112_27_gram1042_run0 :=
  box12112_27_gram1042_run0_eq

def box12112_27_gram1042 : Tree 12 := .close 30 0xb1a5a1b4a154b172b142b43242b143514251b42154bab2635182b372b172b432b13242514321813072854285b563b2635182b372b362816280628632
private theorem box12112_27_gram1042_checked : box12112_27_gram1042.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1040_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1042_run (by decide +kernel)

def box12112_27_gram1040 : Tree 12 := .split 28 0xb263b372b362b263b372b362b263b3724210b263b372b36240318673b2637263b3724391728576837563b263726393629162653261326032 2 8 (-107299416468304) box12112_27_gram1041 box12112_27_gram1042
private theorem box12112_27_gram1040_checked : box12112_27_gram1040.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1038_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1040_run box12112_27_gram1040_left_eq box12112_27_gram1040_right_eq box12112_27_gram1041_checked box12112_27_gram1042_checked

def box12112_27_gram1038 : Tree 12 := .split 8 0x9271b12072857263b063425351322130 3 6 (102968586979595) box12112_27_gram1039 box12112_27_gram1040
private theorem box12112_27_gram1038_checked : box12112_27_gram1038.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1036_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1038_run box12112_27_gram1038_left_eq box12112_27_gram1038_right_eq box12112_27_gram1039_checked box12112_27_gram1040_checked

def box12112_27_gram1036 : Tree 12 := .split 0 0x0 2 3 (75893301770879) box12112_27_gram1037 box12112_27_gram1038
private theorem box12112_27_gram1036_checked : box12112_27_gram1036.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1035_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1036_run box12112_27_gram1036_left_eq box12112_27_gram1036_right_eq box12112_27_gram1037_checked box12112_27_gram1038_checked

private def box12112_27_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1035_right.bind (run row12112Orientation.signs 10 0x3287728372807230728570837063806286528632))).map Grid.toRows)
private def box12112_27_gram1043_run0 : Option (Grid 12) := box12112_27_gram1043_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1043_run0_eq : (box12112_27_gram1035_right.bind (run row12112Orientation.signs 10 0x3287728372807230728570837063806286528632)) = box12112_27_gram1043_run0 := by decide +kernel

private theorem box12112_27_gram1043_run : box12112_27_gram1035_right.bind (run row12112Orientation.signs 10 0x3287728372807230728570837063806286528632) = box12112_27_gram1043_run0 :=
  box12112_27_gram1043_run0_eq

def box12112_27_gram1043 : Tree 12 := .close 10 0x3287728372807230728570837063806286528632
private theorem box12112_27_gram1043_checked : box12112_27_gram1043.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1035_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1043_run (by decide +kernel)

def box12112_27_gram1035 : Tree 12 := .split 6 0x512076837563506365326032 2 8 (-96003797649718) box12112_27_gram1036 box12112_27_gram1043
private theorem box12112_27_gram1035_checked : box12112_27_gram1035.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1015_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1035_run box12112_27_gram1035_left_eq box12112_27_gram1035_right_eq box12112_27_gram1036_checked box12112_27_gram1043_checked

def box12112_27_gram1015 : Tree 12 := .split 1 0x2130 3 6 (91191764884487) box12112_27_gram1016 box12112_27_gram1035
private theorem box12112_27_gram1015_checked : box12112_27_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1011_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1015_run box12112_27_gram1015_left_eq box12112_27_gram1015_right_eq box12112_27_gram1016_checked box12112_27_gram1035_checked

def box12112_27_gram1011 : Tree 12 := .split 1 0x6582 2 3 (60005562759987) box12112_27_gram1012 box12112_27_gram1015
private theorem box12112_27_gram1011_checked : box12112_27_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1010_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1011_run box12112_27_gram1011_left_eq box12112_27_gram1011_right_eq box12112_27_gram1012_checked box12112_27_gram1015_checked

private def box12112_27_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1010_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_27_gram1044_run0 : Option (Grid 12) := box12112_27_gram1044_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1044_run0_eq : (box12112_27_gram1010_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_27_gram1044_run0 := by decide +kernel

private theorem box12112_27_gram1044_run : box12112_27_gram1010_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_27_gram1044_run0 :=
  box12112_27_gram1044_run0_eq

private def box12112_27_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1044_run0 0 0 2 3 (60005562759987) false).map Grid.toRows)
private def box12112_27_gram1044_left : Option (Grid 12) := box12112_27_gram1044_leftRows.map Grid.ofRows
private theorem box12112_27_gram1044_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1044_run0 0 0 2 3 (60005562759987) false = box12112_27_gram1044_left := by decide +kernel

private def box12112_27_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1044_run0 0 0 2 3 (60005562759987) true).map Grid.toRows)
private def box12112_27_gram1044_right : Option (Grid 12) := box12112_27_gram1044_rightRows.map Grid.ofRows
private theorem box12112_27_gram1044_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1044_run0 0 0 2 3 (60005562759987) true = box12112_27_gram1044_right := by decide +kernel

private def box12112_27_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1044_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032))).map Grid.toRows)
private def box12112_27_gram1045_run0 : Option (Grid 12) := box12112_27_gram1045_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1045_run0_eq : (box12112_27_gram1044_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032)) = box12112_27_gram1045_run0 := by decide +kernel

private theorem box12112_27_gram1045_run : box12112_27_gram1044_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032) = box12112_27_gram1045_run0 :=
  box12112_27_gram1045_run0_eq

def box12112_27_gram1045 : Tree 12 := .close 7 0x6052653265825062862060826032
private theorem box12112_27_gram1045_checked : box12112_27_gram1045.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1044_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1045_run (by decide +kernel)

private def box12112_27_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1044_right.bind (run row12112Orientation.signs 14 0x83218160861032102186618321838163618260828132613260322130))).map Grid.toRows)
private def box12112_27_gram1046_run0 : Option (Grid 12) := box12112_27_gram1046_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1046_run0_eq : (box12112_27_gram1044_right.bind (run row12112Orientation.signs 14 0x83218160861032102186618321838163618260828132613260322130)) = box12112_27_gram1046_run0 := by decide +kernel

private theorem box12112_27_gram1046_run : box12112_27_gram1044_right.bind (run row12112Orientation.signs 14 0x83218160861032102186618321838163618260828132613260322130) = box12112_27_gram1046_run0 :=
  box12112_27_gram1046_run0_eq

def box12112_27_gram1046 : Tree 12 := .close 14 0x83218160861032102186618321838163618260828132613260322130
private theorem box12112_27_gram1046_checked : box12112_27_gram1046.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1044_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1046_run (by decide +kernel)

def box12112_27_gram1044 : Tree 12 := .split 1 0x6582 2 3 (60005562759987) box12112_27_gram1045 box12112_27_gram1046
private theorem box12112_27_gram1044_checked : box12112_27_gram1044.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1010_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1044_run box12112_27_gram1044_left_eq box12112_27_gram1044_right_eq box12112_27_gram1045_checked box12112_27_gram1046_checked

def box12112_27_gram1010 : Tree 12 := .split 3 0x613076838673 2 8 (-73412560012547) box12112_27_gram1011 box12112_27_gram1044
theorem box12112_27_gram1010_checked : box12112_27_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram922_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1010_run box12112_27_gram1010_left_eq box12112_27_gram1010_right_eq box12112_27_gram1011_checked box12112_27_gram1044_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
