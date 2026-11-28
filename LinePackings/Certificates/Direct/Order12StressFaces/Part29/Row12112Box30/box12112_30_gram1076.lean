module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1075_left.bind (run row12112Orientation.signs 6 0x756372637683516265326132))).map Grid.toRows)
private def box12112_30_gram1076_run0 : Option (Grid 12) := box12112_30_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1076_run0_eq : (box12112_30_gram1075_left.bind (run row12112Orientation.signs 6 0x756372637683516265326132)) = box12112_30_gram1076_run0 := by decide +kernel

private theorem box12112_30_gram1076_run : box12112_30_gram1075_left.bind (run row12112Orientation.signs 6 0x756372637683516265326132) = box12112_30_gram1076_run0 :=
  box12112_30_gram1076_run0_eq

private def box12112_30_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1076_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram1076_left : Option (Grid 12) := box12112_30_gram1076_leftRows.map Grid.ofRows
private theorem box12112_30_gram1076_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1076_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram1076_left := by decide +kernel

private def box12112_30_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1076_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram1076_right : Option (Grid 12) := box12112_30_gram1076_rightRows.map Grid.ofRows
private theorem box12112_30_gram1076_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1076_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram1076_right := by decide +kernel

private def box12112_30_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1076_left.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_30_gram1077_run0 : Option (Grid 12) := box12112_30_gram1077_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1077_run0_eq : (box12112_30_gram1076_left.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_30_gram1077_run0 := by decide +kernel

private theorem box12112_30_gram1077_run : box12112_30_gram1076_left.bind (run row12112Orientation.signs 2 0x91727285) = box12112_30_gram1077_run0 :=
  box12112_30_gram1077_run0_eq

private def box12112_30_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1077_run0 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram1077_left : Option (Grid 12) := box12112_30_gram1077_leftRows.map Grid.ofRows
private theorem box12112_30_gram1077_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1077_run0 0 0 2 3 (77231597979824) false = box12112_30_gram1077_left := by decide +kernel

private def box12112_30_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1077_run0 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram1077_right : Option (Grid 12) := box12112_30_gram1077_rightRows.map Grid.ofRows
private theorem box12112_30_gram1077_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1077_run0 0 0 2 3 (77231597979824) true = box12112_30_gram1077_right := by decide +kernel

private def box12112_30_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1077_left.bind (run row12112Orientation.signs 4 0x9271b16272632130))).map Grid.toRows)
private def box12112_30_gram1078_run0 : Option (Grid 12) := box12112_30_gram1078_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1078_run0_eq : (box12112_30_gram1077_left.bind (run row12112Orientation.signs 4 0x9271b16272632130)) = box12112_30_gram1078_run0 := by decide +kernel

private theorem box12112_30_gram1078_run : box12112_30_gram1077_left.bind (run row12112Orientation.signs 4 0x9271b16272632130) = box12112_30_gram1078_run0 :=
  box12112_30_gram1078_run0_eq

private def box12112_30_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1078_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram1078_left : Option (Grid 12) := box12112_30_gram1078_leftRows.map Grid.ofRows
private theorem box12112_30_gram1078_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1078_run0 0 0 3 6 (80466550703160) false = box12112_30_gram1078_left := by decide +kernel

private def box12112_30_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1078_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram1078_right : Option (Grid 12) := box12112_30_gram1078_rightRows.map Grid.ofRows
private theorem box12112_30_gram1078_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1078_run0 0 0 3 6 (80466550703160) true = box12112_30_gram1078_right := by decide +kernel

private def box12112_30_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1078_left.bind (run row12112Orientation.signs 4 0x7563726376836532))).map Grid.toRows)
private def box12112_30_gram1079_run0 : Option (Grid 12) := box12112_30_gram1079_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1079_run0_eq : (box12112_30_gram1078_left.bind (run row12112Orientation.signs 4 0x7563726376836532)) = box12112_30_gram1079_run0 := by decide +kernel

private theorem box12112_30_gram1079_run : box12112_30_gram1078_left.bind (run row12112Orientation.signs 4 0x7563726376836532) = box12112_30_gram1079_run0 :=
  box12112_30_gram1079_run0_eq

private def box12112_30_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1079_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1079_left : Option (Grid 12) := box12112_30_gram1079_leftRows.map Grid.ofRows
private theorem box12112_30_gram1079_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1079_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1079_left := by decide +kernel

private def box12112_30_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1079_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1079_right : Option (Grid 12) := box12112_30_gram1079_rightRows.map Grid.ofRows
private theorem box12112_30_gram1079_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1079_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1079_right := by decide +kernel

private def box12112_30_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1079_left.bind (run row12112Orientation.signs 10 0xb372b263b3728173b263b372713272837285b263))).map Grid.toRows)
private def box12112_30_gram1080_run0 : Option (Grid 12) := box12112_30_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1080_run0_eq : (box12112_30_gram1079_left.bind (run row12112Orientation.signs 10 0xb372b263b3728173b263b372713272837285b263)) = box12112_30_gram1080_run0 := by decide +kernel

private theorem box12112_30_gram1080_run : box12112_30_gram1079_left.bind (run row12112Orientation.signs 10 0xb372b263b3728173b263b372713272837285b263) = box12112_30_gram1080_run0 :=
  box12112_30_gram1080_run0_eq

private def box12112_30_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1080_run0 0 0 2 3 (69339060308787) false).map Grid.toRows)
private def box12112_30_gram1080_left : Option (Grid 12) := box12112_30_gram1080_leftRows.map Grid.ofRows
private theorem box12112_30_gram1080_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1080_run0 0 0 2 3 (69339060308787) false = box12112_30_gram1080_left := by decide +kernel

private def box12112_30_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1080_run0 0 0 2 3 (69339060308787) true).map Grid.toRows)
private def box12112_30_gram1080_right : Option (Grid 12) := box12112_30_gram1080_rightRows.map Grid.ofRows
private theorem box12112_30_gram1080_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1080_run0 0 0 2 3 (69339060308787) true = box12112_30_gram1080_right := by decide +kernel

private def box12112_30_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1080_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_30_gram1081_run0 : Option (Grid 12) := box12112_30_gram1081_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1081_run0_eq : (box12112_30_gram1080_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130)) = box12112_30_gram1081_run0 := by decide +kernel

private theorem box12112_30_gram1081_run : box12112_30_gram1080_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130) = box12112_30_gram1081_run0 :=
  box12112_30_gram1081_run0_eq

def box12112_30_gram1081 : Tree 12 := .close 13 0xb1a5a194b5635382518291626532b13281326132513292712130
private theorem box12112_30_gram1081_checked : box12112_30_gram1081.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1080_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1081_run (by decide +kernel)

private def box12112_30_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1080_right.bind (run row12112Orientation.signs 20 0xb1a4a152b432a2b143914251b1a5a194b563b2635382518293629162b13281326132513292712130))).map Grid.toRows)
private def box12112_30_gram1082_run0 : Option (Grid 12) := box12112_30_gram1082_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1082_run0_eq : (box12112_30_gram1080_right.bind (run row12112Orientation.signs 20 0xb1a4a152b432a2b143914251b1a5a194b563b2635382518293629162b13281326132513292712130)) = box12112_30_gram1082_run0 := by decide +kernel

private theorem box12112_30_gram1082_run : box12112_30_gram1080_right.bind (run row12112Orientation.signs 20 0xb1a4a152b432a2b143914251b1a5a194b563b2635382518293629162b13281326132513292712130) = box12112_30_gram1082_run0 :=
  box12112_30_gram1082_run0_eq

def box12112_30_gram1082 : Tree 12 := .close 20 0xb1a4a152b432a2b143914251b1a5a194b563b2635382518293629162b13281326132513292712130
private theorem box12112_30_gram1082_checked : box12112_30_gram1082.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1080_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1082_run (by decide +kernel)

def box12112_30_gram1080 : Tree 12 := .split 10 0xb372b263b3728173b263b372713272837285b263 2 3 (69339060308787) box12112_30_gram1081 box12112_30_gram1082
private theorem box12112_30_gram1080_checked : box12112_30_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1079_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1080_run box12112_30_gram1080_left_eq box12112_30_gram1080_right_eq box12112_30_gram1081_checked box12112_30_gram1082_checked

private def box12112_30_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1079_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_30_gram1083_run0 : Option (Grid 12) := box12112_30_gram1083_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1083_run0_eq : (box12112_30_gram1079_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_30_gram1083_run0 := by decide +kernel

private theorem box12112_30_gram1083_run : box12112_30_gram1079_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_30_gram1083_run0 :=
  box12112_30_gram1083_run0_eq

def box12112_30_gram1083 : Tree 12 := .close 2 0x86528632
private theorem box12112_30_gram1083_checked : box12112_30_gram1083.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1079_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1083_run (by decide +kernel)

def box12112_30_gram1079 : Tree 12 := .split 4 0x7563726376836532 2 8 (-108467895340889) box12112_30_gram1080 box12112_30_gram1083
private theorem box12112_30_gram1079_checked : box12112_30_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1078_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1079_run box12112_30_gram1079_left_eq box12112_30_gram1079_right_eq box12112_30_gram1080_checked box12112_30_gram1083_checked

private def box12112_30_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1078_right.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857563b2637263b372728576837563b2637263916265326132))).map Grid.toRows)
private def box12112_30_gram1084_run0 : Option (Grid 12) := box12112_30_gram1084_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1084_run0_eq : (box12112_30_gram1078_right.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857563b2637263b372728576837563b2637263916265326132)) = box12112_30_gram1084_run0 := by decide +kernel

private theorem box12112_30_gram1084_run : box12112_30_gram1078_right.bind (run row12112Orientation.signs 30 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857563b2637263b372728576837563b2637263916265326132) = box12112_30_gram1084_run0 :=
  box12112_30_gram1084_run0_eq

private def box12112_30_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1084_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1084_left : Option (Grid 12) := box12112_30_gram1084_leftRows.map Grid.ofRows
private theorem box12112_30_gram1084_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1084_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1084_left := by decide +kernel

private def box12112_30_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1084_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1084_right : Option (Grid 12) := box12112_30_gram1084_rightRows.map Grid.ofRows
private theorem box12112_30_gram1084_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1084_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1084_right := by decide +kernel

private def box12112_30_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1084_left.bind (run row12112Orientation.signs 32 0xb194b982b432b1324321429742a592734391a2b893b6a8b5b873b263b582b972b372b3629362b8329286b8738673b263b372b36276327283b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_30_gram1085_run0 : Option (Grid 12) := box12112_30_gram1085_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1085_run0_eq : (box12112_30_gram1084_left.bind (run row12112Orientation.signs 32 0xb194b982b432b1324321429742a592734391a2b893b6a8b5b873b263b582b972b372b3629362b8329286b8738673b263b372b36276327283b263b372b3627285b263b372b362)) = box12112_30_gram1085_run0 := by decide +kernel

private def box12112_30_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1085_run0.bind (run row12112Orientation.signs 3 0xb194b982b432))).map Grid.toRows)
private def box12112_30_gram1085_run32 : Option (Grid 12) := box12112_30_gram1085_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1085_run32_eq : (box12112_30_gram1085_run0.bind (run row12112Orientation.signs 3 0xb194b982b432)) = box12112_30_gram1085_run32 := by decide +kernel

private theorem box12112_30_gram1085_run : box12112_30_gram1084_left.bind (run row12112Orientation.signs 35 0xb194b982b432b1324321429742a592734391a2b893b6a8b5b873b263b582b972b372b3629362b8329286b8738673b263b372b36276327283b263b372b3627285b263b372b362) = box12112_30_gram1085_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb194b982b432b1324321429742a592734391a2b893b6a8b5b873b263b582b972b372b3629362b8329286b8738673b263b372b36276327283b263b372b3627285b263b372b362 box12112_30_gram1085_run0_eq (box12112_30_gram1085_run32_eq)

def box12112_30_gram1085 : Tree 12 := .close 35 0xb194b982b432b1324321429742a592734391a2b893b6a8b5b873b263b582b972b372b3629362b8329286b8738673b263b372b36276327283b263b372b3627285b263b372b362
private theorem box12112_30_gram1085_checked : box12112_30_gram1085.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1084_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1085_run (by decide +kernel)

private def box12112_30_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1084_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_30_gram1086_run0 : Option (Grid 12) := box12112_30_gram1086_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1086_run0_eq : (box12112_30_gram1084_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_30_gram1086_run0 := by decide +kernel

private theorem box12112_30_gram1086_run : box12112_30_gram1084_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_30_gram1086_run0 :=
  box12112_30_gram1086_run0_eq

def box12112_30_gram1086 : Tree 12 := .close 3 0x836286528632
private theorem box12112_30_gram1086_checked : box12112_30_gram1086.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1084_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1086_run (by decide +kernel)

def box12112_30_gram1084 : Tree 12 := .split 30 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857563b2637263b372728576837563b2637263916265326132 2 8 (-108467895340889) box12112_30_gram1085 box12112_30_gram1086
private theorem box12112_30_gram1084_checked : box12112_30_gram1084.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1078_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1084_run box12112_30_gram1084_left_eq box12112_30_gram1084_right_eq box12112_30_gram1085_checked box12112_30_gram1086_checked

def box12112_30_gram1078 : Tree 12 := .split 4 0x9271b16272632130 3 6 (80466550703160) box12112_30_gram1079 box12112_30_gram1084
private theorem box12112_30_gram1078_checked : box12112_30_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1077_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1078_run box12112_30_gram1078_left_eq box12112_30_gram1078_right_eq box12112_30_gram1079_checked box12112_30_gram1084_checked

private def box12112_30_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1077_right.bind (run row12112Orientation.signs 9 0x9271b160b063425391625132603292712130))).map Grid.toRows)
private def box12112_30_gram1087_run0 : Option (Grid 12) := box12112_30_gram1087_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1087_run0_eq : (box12112_30_gram1077_right.bind (run row12112Orientation.signs 9 0x9271b160b063425391625132603292712130)) = box12112_30_gram1087_run0 := by decide +kernel

private theorem box12112_30_gram1087_run : box12112_30_gram1077_right.bind (run row12112Orientation.signs 9 0x9271b160b063425391625132603292712130) = box12112_30_gram1087_run0 :=
  box12112_30_gram1087_run0_eq

private def box12112_30_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1087_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram1087_left : Option (Grid 12) := box12112_30_gram1087_leftRows.map Grid.ofRows
private theorem box12112_30_gram1087_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1087_run0 0 0 3 6 (80466550703160) false = box12112_30_gram1087_left := by decide +kernel

private def box12112_30_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1087_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram1087_right : Option (Grid 12) := box12112_30_gram1087_rightRows.map Grid.ofRows
private theorem box12112_30_gram1087_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1087_run0 0 0 3 6 (80466550703160) true = box12112_30_gram1087_right := by decide +kernel

private def box12112_30_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1087_left.bind (run row12112Orientation.signs 3 0x756372637683))).map Grid.toRows)
private def box12112_30_gram1088_run0 : Option (Grid 12) := box12112_30_gram1088_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1088_run0_eq : (box12112_30_gram1087_left.bind (run row12112Orientation.signs 3 0x756372637683)) = box12112_30_gram1088_run0 := by decide +kernel

private theorem box12112_30_gram1088_run : box12112_30_gram1087_left.bind (run row12112Orientation.signs 3 0x756372637683) = box12112_30_gram1088_run0 :=
  box12112_30_gram1088_run0_eq

private def box12112_30_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1088_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1088_left : Option (Grid 12) := box12112_30_gram1088_leftRows.map Grid.ofRows
private theorem box12112_30_gram1088_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1088_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1088_left := by decide +kernel

private def box12112_30_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1088_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1088_right : Option (Grid 12) := box12112_30_gram1088_rightRows.map Grid.ofRows
private theorem box12112_30_gram1088_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1088_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1088_right := by decide +kernel

private def box12112_30_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1088_left.bind (run row12112Orientation.signs 7 0xb263b3727285b263752172857283))).map Grid.toRows)
private def box12112_30_gram1089_run0 : Option (Grid 12) := box12112_30_gram1089_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1089_run0_eq : (box12112_30_gram1088_left.bind (run row12112Orientation.signs 7 0xb263b3727285b263752172857283)) = box12112_30_gram1089_run0 := by decide +kernel

private theorem box12112_30_gram1089_run : box12112_30_gram1088_left.bind (run row12112Orientation.signs 7 0xb263b3727285b263752172857283) = box12112_30_gram1089_run0 :=
  box12112_30_gram1089_run0_eq

private def box12112_30_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1089_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1089_left : Option (Grid 12) := box12112_30_gram1089_leftRows.map Grid.ofRows
private theorem box12112_30_gram1089_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1089_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1089_left := by decide +kernel

private def box12112_30_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1089_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1089_right : Option (Grid 12) := box12112_30_gram1089_rightRows.map Grid.ofRows
private theorem box12112_30_gram1089_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1089_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1089_right := by decide +kernel

private def box12112_30_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1089_left.bind (run row12112Orientation.signs 32 0xb241b421b2634263b372b172b342432142304296b263b372b4324031432164304210b263b372403143217285b263b372439175214210936291626132513260322130))).map Grid.toRows)
private def box12112_30_gram1090_run0 : Option (Grid 12) := box12112_30_gram1090_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1090_run0_eq : (box12112_30_gram1089_left.bind (run row12112Orientation.signs 32 0xb241b421b2634263b372b172b342432142304296b263b372b4324031432164304210b263b372403143217285b263b372439175214210936291626132513260322130)) = box12112_30_gram1090_run0 := by decide +kernel

private def box12112_30_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1090_run0.bind (run row12112Orientation.signs 1 0xb241))).map Grid.toRows)
private def box12112_30_gram1090_run32 : Option (Grid 12) := box12112_30_gram1090_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1090_run32_eq : (box12112_30_gram1090_run0.bind (run row12112Orientation.signs 1 0xb241)) = box12112_30_gram1090_run32 := by decide +kernel

private theorem box12112_30_gram1090_run : box12112_30_gram1089_left.bind (run row12112Orientation.signs 33 0xb241b421b2634263b372b172b342432142304296b263b372b4324031432164304210b263b372403143217285b263b372439175214210936291626132513260322130) = box12112_30_gram1090_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb241b421b2634263b372b172b342432142304296b263b372b4324031432164304210b263b372403143217285b263b372439175214210936291626132513260322130 box12112_30_gram1090_run0_eq (box12112_30_gram1090_run32_eq)

def box12112_30_gram1090 : Tree 12 := .close 33 0xb241b421b2634263b372b172b342432142304296b263b372b4324031432164304210b263b372403143217285b263b372439175214210936291626132513260322130
private theorem box12112_30_gram1090_checked : box12112_30_gram1090.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1089_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1090_run (by decide +kernel)

private def box12112_30_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1089_right.bind (run row12112Orientation.signs 32 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37293629162813261325132603275212130))).map Grid.toRows)
private def box12112_30_gram1091_run0 : Option (Grid 12) := box12112_30_gram1091_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1091_run0_eq : (box12112_30_gram1089_right.bind (run row12112Orientation.signs 32 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37293629162813261325132603275212130)) = box12112_30_gram1091_run0 := by decide +kernel

private def box12112_30_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1091_run0.bind (run row12112Orientation.signs 10 0xb1424261b241b421643042306194b26342634063))).map Grid.toRows)
private def box12112_30_gram1091_run32 : Option (Grid 12) := box12112_30_gram1091_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1091_run32_eq : (box12112_30_gram1091_run0.bind (run row12112Orientation.signs 10 0xb1424261b241b421643042306194b26342634063)) = box12112_30_gram1091_run32 := by decide +kernel

private theorem box12112_30_gram1091_run : box12112_30_gram1089_right.bind (run row12112Orientation.signs 42 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37293629162813261325132603275212130) = box12112_30_gram1091_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37293629162813261325132603275212130 box12112_30_gram1091_run0_eq (box12112_30_gram1091_run32_eq)

def box12112_30_gram1091 : Tree 12 := .close 42 0xb1424261b241b421643042306194b26342634063b372b172b43240314321643042304210b263b372403143217285b263b3724391425175214210728572837183b263b37293629162813261325132603275212130
private theorem box12112_30_gram1091_checked : box12112_30_gram1091.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1089_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1091_run (by decide +kernel)

def box12112_30_gram1089 : Tree 12 := .split 7 0xb263b3727285b263752172857283 2 3 (85124135650861) box12112_30_gram1090 box12112_30_gram1091
private theorem box12112_30_gram1089_checked : box12112_30_gram1089.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1088_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1089_run box12112_30_gram1089_left_eq box12112_30_gram1089_right_eq box12112_30_gram1090_checked box12112_30_gram1091_checked

private def box12112_30_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1088_right.bind (run row12112Orientation.signs 3 0xb3877285b863))).map Grid.toRows)
private def box12112_30_gram1092_run0 : Option (Grid 12) := box12112_30_gram1092_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1092_run0_eq : (box12112_30_gram1088_right.bind (run row12112Orientation.signs 3 0xb3877285b863)) = box12112_30_gram1092_run0 := by decide +kernel

private theorem box12112_30_gram1092_run : box12112_30_gram1088_right.bind (run row12112Orientation.signs 3 0xb3877285b863) = box12112_30_gram1092_run0 :=
  box12112_30_gram1092_run0_eq

private def box12112_30_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1092_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1092_left : Option (Grid 12) := box12112_30_gram1092_leftRows.map Grid.ofRows
private theorem box12112_30_gram1092_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1092_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1092_left := by decide +kernel

private def box12112_30_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1092_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1092_right : Option (Grid 12) := box12112_30_gram1092_rightRows.map Grid.ofRows
private theorem box12112_30_gram1092_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1092_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1092_right := by decide +kernel

private def box12112_30_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1092_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130))).map Grid.toRows)
private def box12112_30_gram1093_run0 : Option (Grid 12) := box12112_30_gram1093_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1093_run0_eq : (box12112_30_gram1092_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130)) = box12112_30_gram1093_run0 := by decide +kernel

private theorem box12112_30_gram1093_run : box12112_30_gram1092_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130) = box12112_30_gram1093_run0 :=
  box12112_30_gram1093_run0_eq

def box12112_30_gram1093 : Tree 12 := .close 15 0x21b7b1a5b563b263b372653271325132a1947283b2635382916261322130
private theorem box12112_30_gram1093_checked : box12112_30_gram1093.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1092_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1093_run (by decide +kernel)

private def box12112_30_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1092_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a1946194a982b172a142b4329261426140314321643042306194b26342634063b37240314321643042304210b263b372403143217285b263b37243914251752142107285b26372639362916261325132603275212130))).map Grid.toRows)
private def box12112_30_gram1094_run0 : Option (Grid 12) := box12112_30_gram1094_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1094_run0_eq : (box12112_30_gram1092_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a1946194a982b172a142b4329261426140314321643042306194b26342634063b37240314321643042304210b263b372403143217285b263b37243914251752142107285b26372639362916261325132603275212130)) = box12112_30_gram1094_run0 := by decide +kernel

private def box12112_30_gram1094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1094_run0.bind (run row12112Orientation.signs 18 0xb172b142b432b26142614230b1a4a1946194a982b172a142b43292614261403143216430))).map Grid.toRows)
private def box12112_30_gram1094_run32 : Option (Grid 12) := box12112_30_gram1094_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1094_run32_eq : (box12112_30_gram1094_run0.bind (run row12112Orientation.signs 18 0xb172b142b432b26142614230b1a4a1946194a982b172a142b43292614261403143216430)) = box12112_30_gram1094_run32 := by decide +kernel

private theorem box12112_30_gram1094_run : box12112_30_gram1092_right.bind (run row12112Orientation.signs 50 0xb172b142b432b26142614230b1a4a1946194a982b172a142b4329261426140314321643042306194b26342634063b37240314321643042304210b263b372403143217285b263b37243914251752142107285b26372639362916261325132603275212130) = box12112_30_gram1094_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb172b142b432b26142614230b1a4a1946194a982b172a142b4329261426140314321643042306194b26342634063b37240314321643042304210b263b372403143217285b263b37243914251752142107285b26372639362916261325132603275212130 box12112_30_gram1094_run0_eq (box12112_30_gram1094_run32_eq)

def box12112_30_gram1094 : Tree 12 := .close 50 0xb172b142b432b26142614230b1a4a1946194a982b172a142b4329261426140314321643042306194b26342634063b37240314321643042304210b263b372403143217285b263b37243914251752142107285b26372639362916261325132603275212130
private theorem box12112_30_gram1094_checked : box12112_30_gram1094.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1092_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1094_run (by decide +kernel)

def box12112_30_gram1092 : Tree 12 := .split 3 0xb3877285b863 2 3 (85124135650861) box12112_30_gram1093 box12112_30_gram1094
private theorem box12112_30_gram1092_checked : box12112_30_gram1092.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1088_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1092_run box12112_30_gram1092_left_eq box12112_30_gram1092_right_eq box12112_30_gram1093_checked box12112_30_gram1094_checked

def box12112_30_gram1088 : Tree 12 := .split 3 0x756372637683 2 8 (-108467895340889) box12112_30_gram1089 box12112_30_gram1092
private theorem box12112_30_gram1088_checked : box12112_30_gram1088.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1087_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1088_run box12112_30_gram1088_left_eq box12112_30_gram1088_right_eq box12112_30_gram1089_checked box12112_30_gram1092_checked

private def box12112_30_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1087_right.bind (run row12112Orientation.signs 14 0x43914210936292714031752172857563726343917683936291626132))).map Grid.toRows)
private def box12112_30_gram1095_run0 : Option (Grid 12) := box12112_30_gram1095_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1095_run0_eq : (box12112_30_gram1087_right.bind (run row12112Orientation.signs 14 0x43914210936292714031752172857563726343917683936291626132)) = box12112_30_gram1095_run0 := by decide +kernel

private theorem box12112_30_gram1095_run : box12112_30_gram1087_right.bind (run row12112Orientation.signs 14 0x43914210936292714031752172857563726343917683936291626132) = box12112_30_gram1095_run0 :=
  box12112_30_gram1095_run0_eq

private def box12112_30_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1095_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1095_left : Option (Grid 12) := box12112_30_gram1095_leftRows.map Grid.ofRows
private theorem box12112_30_gram1095_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1095_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1095_left := by decide +kernel

private def box12112_30_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1095_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1095_right : Option (Grid 12) := box12112_30_gram1095_rightRows.map Grid.ofRows
private theorem box12112_30_gram1095_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1095_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1095_right := by decide +kernel

private def box12112_30_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1095_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_30_gram1096_run0 : Option (Grid 12) := box12112_30_gram1096_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1096_run0_eq : (box12112_30_gram1095_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_30_gram1096_run0 := by decide +kernel

private theorem box12112_30_gram1096_run : box12112_30_gram1095_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_30_gram1096_run0 :=
  box12112_30_gram1096_run0_eq

private def box12112_30_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1096_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1096_left : Option (Grid 12) := box12112_30_gram1096_leftRows.map Grid.ofRows
private theorem box12112_30_gram1096_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1096_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1096_left := by decide +kernel

private def box12112_30_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1096_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1096_right : Option (Grid 12) := box12112_30_gram1096_rightRows.map Grid.ofRows
private theorem box12112_30_gram1096_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1096_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1096_right := by decide +kernel

private def box12112_30_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1096_left.bind (run row12112Orientation.signs 28 0xb2414263b172b241b421432142304296b263b372b172b432403143216430423042107183b26372638163b372815251326032403143212130))).map Grid.toRows)
private def box12112_30_gram1097_run0 : Option (Grid 12) := box12112_30_gram1097_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1097_run0_eq : (box12112_30_gram1096_left.bind (run row12112Orientation.signs 28 0xb2414263b172b241b421432142304296b263b372b172b432403143216430423042107183b26372638163b372815251326032403143212130)) = box12112_30_gram1097_run0 := by decide +kernel

private theorem box12112_30_gram1097_run : box12112_30_gram1096_left.bind (run row12112Orientation.signs 28 0xb2414263b172b241b421432142304296b263b372b172b432403143216430423042107183b26372638163b372815251326032403143212130) = box12112_30_gram1097_run0 :=
  box12112_30_gram1097_run0_eq

def box12112_30_gram1097 : Tree 12 := .close 28 0xb2414263b172b241b421432142304296b263b372b172b432403143216430423042107183b26372638163b372815251326032403143212130
private theorem box12112_30_gram1097_checked : box12112_30_gram1097.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1096_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1097_run (by decide +kernel)

private def box12112_30_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1096_right.bind (run row12112Orientation.signs 27 0x6194917474b2b432b241b4217421432142304296b372b172b4324031432164304230b263743140314321421072834253613260322130))).map Grid.toRows)
private def box12112_30_gram1098_run0 : Option (Grid 12) := box12112_30_gram1098_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1098_run0_eq : (box12112_30_gram1096_right.bind (run row12112Orientation.signs 27 0x6194917474b2b432b241b4217421432142304296b372b172b4324031432164304230b263743140314321421072834253613260322130)) = box12112_30_gram1098_run0 := by decide +kernel

private theorem box12112_30_gram1098_run : box12112_30_gram1096_right.bind (run row12112Orientation.signs 27 0x6194917474b2b432b241b4217421432142304296b372b172b4324031432164304230b263743140314321421072834253613260322130) = box12112_30_gram1098_run0 :=
  box12112_30_gram1098_run0_eq

def box12112_30_gram1098 : Tree 12 := .close 27 0x6194917474b2b432b241b4217421432142304296b372b172b4324031432164304230b263743140314321421072834253613260322130
private theorem box12112_30_gram1098_checked : box12112_30_gram1098.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1096_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1098_run (by decide +kernel)

def box12112_30_gram1096 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (85124135650861) box12112_30_gram1097 box12112_30_gram1098
private theorem box12112_30_gram1096_checked : box12112_30_gram1096.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1095_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1096_run box12112_30_gram1096_left_eq box12112_30_gram1096_right_eq box12112_30_gram1097_checked box12112_30_gram1098_checked

private def box12112_30_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1095_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b37272854285b263))).map Grid.toRows)
private def box12112_30_gram1099_run0 : Option (Grid 12) := box12112_30_gram1099_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1099_run0_eq : (box12112_30_gram1095_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b37272854285b263)) = box12112_30_gram1099_run0 := by decide +kernel

private theorem box12112_30_gram1099_run : box12112_30_gram1095_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b37272854285b263) = box12112_30_gram1099_run0 :=
  box12112_30_gram1099_run0_eq

private def box12112_30_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1099_run0 0 0 2 3 (85124135650861) false).map Grid.toRows)
private def box12112_30_gram1099_left : Option (Grid 12) := box12112_30_gram1099_leftRows.map Grid.ofRows
private theorem box12112_30_gram1099_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1099_run0 0 0 2 3 (85124135650861) false = box12112_30_gram1099_left := by decide +kernel

private def box12112_30_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1099_run0 0 0 2 3 (85124135650861) true).map Grid.toRows)
private def box12112_30_gram1099_right : Option (Grid 12) := box12112_30_gram1099_rightRows.map Grid.ofRows
private theorem box12112_30_gram1099_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1099_run0 0 0 2 3 (85124135650861) true = box12112_30_gram1099_right := by decide +kernel

private def box12112_30_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1099_left.bind (run row12112Orientation.signs 4 0x6382865265325382))).map Grid.toRows)
private def box12112_30_gram1100_run0 : Option (Grid 12) := box12112_30_gram1100_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1100_run0_eq : (box12112_30_gram1099_left.bind (run row12112Orientation.signs 4 0x6382865265325382)) = box12112_30_gram1100_run0 := by decide +kernel

private theorem box12112_30_gram1100_run : box12112_30_gram1099_left.bind (run row12112Orientation.signs 4 0x6382865265325382) = box12112_30_gram1100_run0 :=
  box12112_30_gram1100_run0_eq

def box12112_30_gram1100 : Tree 12 := .close 4 0x6382865265325382
private theorem box12112_30_gram1100_checked : box12112_30_gram1100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1099_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1100_run (by decide +kernel)

private def box12112_30_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1099_right.bind (run row12112Orientation.signs 23 0xb241b4214263b172432142304296b2634063b372b43240314321643042304210b2637263b3726032403143212130))).map Grid.toRows)
private def box12112_30_gram1101_run0 : Option (Grid 12) := box12112_30_gram1101_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1101_run0_eq : (box12112_30_gram1099_right.bind (run row12112Orientation.signs 23 0xb241b4214263b172432142304296b2634063b372b43240314321643042304210b2637263b3726032403143212130)) = box12112_30_gram1101_run0 := by decide +kernel

private theorem box12112_30_gram1101_run : box12112_30_gram1099_right.bind (run row12112Orientation.signs 23 0xb241b4214263b172432142304296b2634063b372b43240314321643042304210b2637263b3726032403143212130) = box12112_30_gram1101_run0 :=
  box12112_30_gram1101_run0_eq

def box12112_30_gram1101 : Tree 12 := .close 23 0xb241b4214263b172432142304296b2634063b372b43240314321643042304210b2637263b3726032403143212130
private theorem box12112_30_gram1101_checked : box12112_30_gram1101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1099_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1101_run (by decide +kernel)

def box12112_30_gram1099 : Tree 12 := .split 9 0xb263b372b263b372b263b37272854285b263 2 3 (85124135650861) box12112_30_gram1100 box12112_30_gram1101
private theorem box12112_30_gram1099_checked : box12112_30_gram1099.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1095_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1099_run box12112_30_gram1099_left_eq box12112_30_gram1099_right_eq box12112_30_gram1100_checked box12112_30_gram1101_checked

def box12112_30_gram1095 : Tree 12 := .split 14 0x43914210936292714031752172857563726343917683936291626132 2 8 (-108467895340889) box12112_30_gram1096 box12112_30_gram1099
private theorem box12112_30_gram1095_checked : box12112_30_gram1095.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1087_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1095_run box12112_30_gram1095_left_eq box12112_30_gram1095_right_eq box12112_30_gram1096_checked box12112_30_gram1099_checked

def box12112_30_gram1087 : Tree 12 := .split 9 0x9271b160b063425391625132603292712130 3 6 (80466550703160) box12112_30_gram1088 box12112_30_gram1095
private theorem box12112_30_gram1087_checked : box12112_30_gram1087.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1077_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1087_run box12112_30_gram1087_left_eq box12112_30_gram1087_right_eq box12112_30_gram1088_checked box12112_30_gram1095_checked

def box12112_30_gram1077 : Tree 12 := .split 2 0x91727285 2 3 (77231597979824) box12112_30_gram1078 box12112_30_gram1087
private theorem box12112_30_gram1077_checked : box12112_30_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1076_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1077_run box12112_30_gram1077_left_eq box12112_30_gram1077_right_eq box12112_30_gram1078_checked box12112_30_gram1087_checked

private theorem box12112_30_gram1102_run : box12112_30_gram1076_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1076_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1076_right

private def box12112_30_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1076_right 0 0 2 3 (77231597979824) false).map Grid.toRows)
private def box12112_30_gram1102_left : Option (Grid 12) := box12112_30_gram1102_leftRows.map Grid.ofRows
private theorem box12112_30_gram1102_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1076_right 0 0 2 3 (77231597979824) false = box12112_30_gram1102_left := by decide +kernel

private def box12112_30_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1076_right 0 0 2 3 (77231597979824) true).map Grid.toRows)
private def box12112_30_gram1102_right : Option (Grid 12) := box12112_30_gram1102_rightRows.map Grid.ofRows
private theorem box12112_30_gram1102_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1076_right 0 0 2 3 (77231597979824) true = box12112_30_gram1102_right := by decide +kernel

private def box12112_30_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1102_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_30_gram1103_run0 : Option (Grid 12) := box12112_30_gram1103_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1103_run0_eq : (box12112_30_gram1102_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_30_gram1103_run0 := by decide +kernel

private theorem box12112_30_gram1103_run : box12112_30_gram1102_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_30_gram1103_run0 :=
  box12112_30_gram1103_run0_eq

def box12112_30_gram1103 : Tree 12 := .close 3 0x865286326532
private theorem box12112_30_gram1103_checked : box12112_30_gram1103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1102_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1103_run (by decide +kernel)

private def box12112_30_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1102_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_30_gram1104_run0 : Option (Grid 12) := box12112_30_gram1104_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1104_run0_eq : (box12112_30_gram1102_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_30_gram1104_run0 := by decide +kernel

private theorem box12112_30_gram1104_run : box12112_30_gram1102_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_30_gram1104_run0 :=
  box12112_30_gram1104_run0_eq

private def box12112_30_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1104_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram1104_left : Option (Grid 12) := box12112_30_gram1104_leftRows.map Grid.ofRows
private theorem box12112_30_gram1104_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1104_run0 0 0 3 6 (80466550703160) false = box12112_30_gram1104_left := by decide +kernel

private def box12112_30_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1104_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram1104_right : Option (Grid 12) := box12112_30_gram1104_rightRows.map Grid.ofRows
private theorem box12112_30_gram1104_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1104_run0 0 0 3 6 (80466550703160) true = box12112_30_gram1104_right := by decide +kernel

private def box12112_30_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1104_left.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_30_gram1105_run0 : Option (Grid 12) := box12112_30_gram1105_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1105_run0_eq : (box12112_30_gram1104_left.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_30_gram1105_run0 := by decide +kernel

private theorem box12112_30_gram1105_run : box12112_30_gram1104_left.bind (run row12112Orientation.signs 2 0x86526532) = box12112_30_gram1105_run0 :=
  box12112_30_gram1105_run0_eq

private def box12112_30_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1105_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1105_left : Option (Grid 12) := box12112_30_gram1105_leftRows.map Grid.ofRows
private theorem box12112_30_gram1105_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1105_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1105_left := by decide +kernel

private def box12112_30_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1105_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1105_right : Option (Grid 12) := box12112_30_gram1105_rightRows.map Grid.ofRows
private theorem box12112_30_gram1105_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1105_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1105_right := by decide +kernel

private def box12112_30_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1105_left.bind (run row12112Orientation.signs 5 0x86528632653263825382))).map Grid.toRows)
private def box12112_30_gram1106_run0 : Option (Grid 12) := box12112_30_gram1106_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1106_run0_eq : (box12112_30_gram1105_left.bind (run row12112Orientation.signs 5 0x86528632653263825382)) = box12112_30_gram1106_run0 := by decide +kernel

private theorem box12112_30_gram1106_run : box12112_30_gram1105_left.bind (run row12112Orientation.signs 5 0x86528632653263825382) = box12112_30_gram1106_run0 :=
  box12112_30_gram1106_run0_eq

def box12112_30_gram1106 : Tree 12 := .close 5 0x86528632653263825382
private theorem box12112_30_gram1106_checked : box12112_30_gram1106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1105_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1106_run (by decide +kernel)

private def box12112_30_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1105_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_30_gram1107_run0 : Option (Grid 12) := box12112_30_gram1107_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1107_run0_eq : (box12112_30_gram1105_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_30_gram1107_run0 := by decide +kernel

private theorem box12112_30_gram1107_run : box12112_30_gram1105_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_30_gram1107_run0 :=
  box12112_30_gram1107_run0_eq

def box12112_30_gram1107 : Tree 12 := .close 1 0x8632
private theorem box12112_30_gram1107_checked : box12112_30_gram1107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1105_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1107_run (by decide +kernel)

def box12112_30_gram1105 : Tree 12 := .split 2 0x86526532 2 8 (-86013174373093) box12112_30_gram1106 box12112_30_gram1107
private theorem box12112_30_gram1105_checked : box12112_30_gram1105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1104_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1105_run box12112_30_gram1105_left_eq box12112_30_gram1105_right_eq box12112_30_gram1106_checked box12112_30_gram1107_checked

private def box12112_30_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1104_right.bind (run row12112Orientation.signs 5 0x21838162865286326132))).map Grid.toRows)
private def box12112_30_gram1108_run0 : Option (Grid 12) := box12112_30_gram1108_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1108_run0_eq : (box12112_30_gram1104_right.bind (run row12112Orientation.signs 5 0x21838162865286326132)) = box12112_30_gram1108_run0 := by decide +kernel

private theorem box12112_30_gram1108_run : box12112_30_gram1104_right.bind (run row12112Orientation.signs 5 0x21838162865286326132) = box12112_30_gram1108_run0 :=
  box12112_30_gram1108_run0_eq

def box12112_30_gram1108 : Tree 12 := .close 5 0x21838162865286326132
private theorem box12112_30_gram1108_checked : box12112_30_gram1108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1104_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1108_run (by decide +kernel)

def box12112_30_gram1104 : Tree 12 := .split 1 0x2130 3 6 (80466550703160) box12112_30_gram1105 box12112_30_gram1108
private theorem box12112_30_gram1104_checked : box12112_30_gram1104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1102_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1104_run box12112_30_gram1104_left_eq box12112_30_gram1104_right_eq box12112_30_gram1105_checked box12112_30_gram1108_checked

def box12112_30_gram1102 : Tree 12 := .split 0 0x0 2 3 (77231597979824) box12112_30_gram1103 box12112_30_gram1104
private theorem box12112_30_gram1102_checked : box12112_30_gram1102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1076_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1102_run box12112_30_gram1102_left_eq box12112_30_gram1102_right_eq box12112_30_gram1103_checked box12112_30_gram1104_checked

def box12112_30_gram1076 : Tree 12 := .split 6 0x756372637683516265326132 2 8 (-97240534856991) box12112_30_gram1077 box12112_30_gram1102
theorem box12112_30_gram1076_checked : box12112_30_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1075_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1076_run box12112_30_gram1076_left_eq box12112_30_gram1076_right_eq box12112_30_gram1077_checked box12112_30_gram1102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
