module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram961_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210603272302130))).map Grid.toRows)
private def box12112_29_gram1121_run0 : Option (Grid 12) := box12112_29_gram1121_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1121_run0_eq : (box12112_29_gram961_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210603272302130)) = box12112_29_gram1121_run0 := by decide +kernel

private theorem box12112_29_gram1121_run : box12112_29_gram961_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210603272302130) = box12112_29_gram1121_run0 :=
  box12112_29_gram1121_run0_eq

private def box12112_29_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1121_run0 0 0 3 6 (68368531466384) false).map Grid.toRows)
private def box12112_29_gram1121_left : Option (Grid 12) := box12112_29_gram1121_leftRows.map Grid.ofRows
private theorem box12112_29_gram1121_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1121_run0 0 0 3 6 (68368531466384) false = box12112_29_gram1121_left := by decide +kernel

private def box12112_29_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1121_run0 0 0 3 6 (68368531466384) true).map Grid.toRows)
private def box12112_29_gram1121_right : Option (Grid 12) := box12112_29_gram1121_rightRows.map Grid.ofRows
private theorem box12112_29_gram1121_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1121_run0 0 0 3 6 (68368531466384) true = box12112_29_gram1121_right := by decide +kernel

private theorem box12112_29_gram1122_run : box12112_29_gram1121_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1121_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1121_left

private def box12112_29_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1121_left 0 0 2 8 (-74327698933507) false).map Grid.toRows)
private def box12112_29_gram1122_left : Option (Grid 12) := box12112_29_gram1122_leftRows.map Grid.ofRows
private theorem box12112_29_gram1122_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1121_left 0 0 2 8 (-74327698933507) false = box12112_29_gram1122_left := by decide +kernel

private def box12112_29_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1121_left 0 0 2 8 (-74327698933507) true).map Grid.toRows)
private def box12112_29_gram1122_right : Option (Grid 12) := box12112_29_gram1122_rightRows.map Grid.ofRows
private theorem box12112_29_gram1122_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1121_left 0 0 2 8 (-74327698933507) true = box12112_29_gram1122_right := by decide +kernel

private def box12112_29_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1122_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram1123_run0 : Option (Grid 12) := box12112_29_gram1123_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1123_run0_eq : (box12112_29_gram1122_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram1123_run0 := by decide +kernel

private theorem box12112_29_gram1123_run : box12112_29_gram1122_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram1123_run0 :=
  box12112_29_gram1123_run0_eq

private def box12112_29_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1123_run0 0 0 3 6 (44875049753697) false).map Grid.toRows)
private def box12112_29_gram1123_left : Option (Grid 12) := box12112_29_gram1123_leftRows.map Grid.ofRows
private theorem box12112_29_gram1123_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1123_run0 0 0 3 6 (44875049753697) false = box12112_29_gram1123_left := by decide +kernel

private def box12112_29_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1123_run0 0 0 3 6 (44875049753697) true).map Grid.toRows)
private def box12112_29_gram1123_right : Option (Grid 12) := box12112_29_gram1123_rightRows.map Grid.ofRows
private theorem box12112_29_gram1123_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1123_run0 0 0 3 6 (44875049753697) true = box12112_29_gram1123_right := by decide +kernel

private def box12112_29_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1123_left.bind (run row12112Orientation.signs 5 0x42515132516265326132))).map Grid.toRows)
private def box12112_29_gram1124_run0 : Option (Grid 12) := box12112_29_gram1124_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1124_run0_eq : (box12112_29_gram1123_left.bind (run row12112Orientation.signs 5 0x42515132516265326132)) = box12112_29_gram1124_run0 := by decide +kernel

private theorem box12112_29_gram1124_run : box12112_29_gram1123_left.bind (run row12112Orientation.signs 5 0x42515132516265326132) = box12112_29_gram1124_run0 :=
  box12112_29_gram1124_run0_eq

private def box12112_29_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1124_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram1124_left : Option (Grid 12) := box12112_29_gram1124_leftRows.map Grid.ofRows
private theorem box12112_29_gram1124_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1124_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram1124_left := by decide +kernel

private def box12112_29_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1124_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram1124_right : Option (Grid 12) := box12112_29_gram1124_rightRows.map Grid.ofRows
private theorem box12112_29_gram1124_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1124_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram1124_right := by decide +kernel

private def box12112_29_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1124_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_29_gram1125_run0 : Option (Grid 12) := box12112_29_gram1125_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1125_run0_eq : (box12112_29_gram1124_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_29_gram1125_run0 := by decide +kernel

private theorem box12112_29_gram1125_run : box12112_29_gram1124_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_29_gram1125_run0 :=
  box12112_29_gram1125_run0_eq

private def box12112_29_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1125_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram1125_left : Option (Grid 12) := box12112_29_gram1125_leftRows.map Grid.ofRows
private theorem box12112_29_gram1125_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1125_run0 0 0 3 6 (33128308897353) false = box12112_29_gram1125_left := by decide +kernel

private def box12112_29_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1125_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram1125_right : Option (Grid 12) := box12112_29_gram1125_rightRows.map Grid.ofRows
private theorem box12112_29_gram1125_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1125_run0 0 0 3 6 (33128308897353) true = box12112_29_gram1125_right := by decide +kernel

private def box12112_29_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1125_left.bind (run row12112Orientation.signs 11 0x86909271907191838673706393629062863276326032))).map Grid.toRows)
private def box12112_29_gram1126_run0 : Option (Grid 12) := box12112_29_gram1126_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1126_run0_eq : (box12112_29_gram1125_left.bind (run row12112Orientation.signs 11 0x86909271907191838673706393629062863276326032)) = box12112_29_gram1126_run0 := by decide +kernel

private theorem box12112_29_gram1126_run : box12112_29_gram1125_left.bind (run row12112Orientation.signs 11 0x86909271907191838673706393629062863276326032) = box12112_29_gram1126_run0 :=
  box12112_29_gram1126_run0_eq

private def box12112_29_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1126_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1126_left : Option (Grid 12) := box12112_29_gram1126_leftRows.map Grid.ofRows
private theorem box12112_29_gram1126_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1126_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1126_left := by decide +kernel

private def box12112_29_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1126_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1126_right : Option (Grid 12) := box12112_29_gram1126_rightRows.map Grid.ofRows
private theorem box12112_29_gram1126_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1126_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1126_right := by decide +kernel

private def box12112_29_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1126_left.bind (run row12112Orientation.signs 4 0x9286926393828632))).map Grid.toRows)
private def box12112_29_gram1127_run0 : Option (Grid 12) := box12112_29_gram1127_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1127_run0_eq : (box12112_29_gram1126_left.bind (run row12112Orientation.signs 4 0x9286926393828632)) = box12112_29_gram1127_run0 := by decide +kernel

private theorem box12112_29_gram1127_run : box12112_29_gram1126_left.bind (run row12112Orientation.signs 4 0x9286926393828632) = box12112_29_gram1127_run0 :=
  box12112_29_gram1127_run0_eq

def box12112_29_gram1127 : Tree 12 := .close 4 0x9286926393828632
private theorem box12112_29_gram1127_checked : box12112_29_gram1127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1126_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1127_run (by decide +kernel)

private def box12112_29_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1126_right.bind (run row12112Orientation.signs 11 0x61946430403143214391918393629286869090629286))).map Grid.toRows)
private def box12112_29_gram1128_run0 : Option (Grid 12) := box12112_29_gram1128_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1128_run0_eq : (box12112_29_gram1126_right.bind (run row12112Orientation.signs 11 0x61946430403143214391918393629286869090629286)) = box12112_29_gram1128_run0 := by decide +kernel

private theorem box12112_29_gram1128_run : box12112_29_gram1126_right.bind (run row12112Orientation.signs 11 0x61946430403143214391918393629286869090629286) = box12112_29_gram1128_run0 :=
  box12112_29_gram1128_run0_eq

def box12112_29_gram1128 : Tree 12 := .close 11 0x61946430403143214391918393629286869090629286
private theorem box12112_29_gram1128_checked : box12112_29_gram1128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1126_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1128_run (by decide +kernel)

def box12112_29_gram1126 : Tree 12 := .split 11 0x86909271907191838673706393629062863276326032 2 8 (-108078129635757) box12112_29_gram1127 box12112_29_gram1128
private theorem box12112_29_gram1126_checked : box12112_29_gram1126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1125_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1126_run box12112_29_gram1126_left_eq box12112_29_gram1126_right_eq box12112_29_gram1127_checked box12112_29_gram1128_checked

private def box12112_29_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1125_right.bind (run row12112Orientation.signs 4 0x9271918386739362))).map Grid.toRows)
private def box12112_29_gram1129_run0 : Option (Grid 12) := box12112_29_gram1129_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1129_run0_eq : (box12112_29_gram1125_right.bind (run row12112Orientation.signs 4 0x9271918386739362)) = box12112_29_gram1129_run0 := by decide +kernel

private theorem box12112_29_gram1129_run : box12112_29_gram1125_right.bind (run row12112Orientation.signs 4 0x9271918386739362) = box12112_29_gram1129_run0 :=
  box12112_29_gram1129_run0_eq

private def box12112_29_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1129_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1129_left : Option (Grid 12) := box12112_29_gram1129_leftRows.map Grid.ofRows
private theorem box12112_29_gram1129_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1129_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1129_left := by decide +kernel

private def box12112_29_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1129_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1129_right : Option (Grid 12) := box12112_29_gram1129_rightRows.map Grid.ofRows
private theorem box12112_29_gram1129_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1129_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1129_right := by decide +kernel

private def box12112_29_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1129_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_29_gram1130_run0 : Option (Grid 12) := box12112_29_gram1130_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1130_run0_eq : (box12112_29_gram1129_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_29_gram1130_run0 := by decide +kernel

private theorem box12112_29_gram1130_run : box12112_29_gram1129_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_29_gram1130_run0 :=
  box12112_29_gram1130_run0_eq

def box12112_29_gram1130 : Tree 12 := .close 2 0x82968632
private theorem box12112_29_gram1130_checked : box12112_29_gram1130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1129_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1130_run (by decide +kernel)

private theorem box12112_29_gram1131_run : box12112_29_gram1129_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1129_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1129_right

private def box12112_29_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1129_right 0 0 2 3 (98870316158220) false).map Grid.toRows)
private def box12112_29_gram1131_left : Option (Grid 12) := box12112_29_gram1131_leftRows.map Grid.ofRows
private theorem box12112_29_gram1131_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1129_right 0 0 2 3 (98870316158220) false = box12112_29_gram1131_left := by decide +kernel

private def box12112_29_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1129_right 0 0 2 3 (98870316158220) true).map Grid.toRows)
private def box12112_29_gram1131_right : Option (Grid 12) := box12112_29_gram1131_rightRows.map Grid.ofRows
private theorem box12112_29_gram1131_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1129_right 0 0 2 3 (98870316158220) true = box12112_29_gram1131_right := by decide +kernel

private def box12112_29_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1131_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130))).map Grid.toRows)
private def box12112_29_gram1132_run0 : Option (Grid 12) := box12112_29_gram1132_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1132_run0_eq : (box12112_29_gram1131_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130)) = box12112_29_gram1132_run0 := by decide +kernel

private theorem box12112_29_gram1132_run : box12112_29_gram1131_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130) = box12112_29_gram1132_run0 :=
  box12112_29_gram1132_run0_eq

def box12112_29_gram1132 : Tree 12 := .close 8 0x61946430403143214310603240212130
private theorem box12112_29_gram1132_checked : box12112_29_gram1132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1131_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1132_run (by decide +kernel)

private def box12112_29_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1131_right.bind (run row12112Orientation.signs 14 0x80968692906292719071928672837183706390628632763281326032))).map Grid.toRows)
private def box12112_29_gram1133_run0 : Option (Grid 12) := box12112_29_gram1133_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1133_run0_eq : (box12112_29_gram1131_right.bind (run row12112Orientation.signs 14 0x80968692906292719071928672837183706390628632763281326032)) = box12112_29_gram1133_run0 := by decide +kernel

private theorem box12112_29_gram1133_run : box12112_29_gram1131_right.bind (run row12112Orientation.signs 14 0x80968692906292719071928672837183706390628632763281326032) = box12112_29_gram1133_run0 :=
  box12112_29_gram1133_run0_eq

def box12112_29_gram1133 : Tree 12 := .close 14 0x80968692906292719071928672837183706390628632763281326032
private theorem box12112_29_gram1133_checked : box12112_29_gram1133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1131_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1133_run (by decide +kernel)

def box12112_29_gram1131 : Tree 12 := .split 0 0x0 2 3 (98870316158220) box12112_29_gram1132 box12112_29_gram1133
private theorem box12112_29_gram1131_checked : box12112_29_gram1131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1129_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1131_run box12112_29_gram1131_left_eq box12112_29_gram1131_right_eq box12112_29_gram1132_checked box12112_29_gram1133_checked

def box12112_29_gram1129 : Tree 12 := .split 4 0x9271918386739362 2 8 (-108078129635757) box12112_29_gram1130 box12112_29_gram1131
private theorem box12112_29_gram1129_checked : box12112_29_gram1129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1125_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1129_run box12112_29_gram1129_left_eq box12112_29_gram1129_right_eq box12112_29_gram1130_checked box12112_29_gram1131_checked

def box12112_29_gram1125 : Tree 12 := .split 3 0x927172838132 3 6 (33128308897353) box12112_29_gram1126 box12112_29_gram1129
private theorem box12112_29_gram1125_checked : box12112_29_gram1125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1124_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1125_run box12112_29_gram1125_left_eq box12112_29_gram1125_right_eq box12112_29_gram1126_checked box12112_29_gram1129_checked

private theorem box12112_29_gram1134_run : box12112_29_gram1124_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1124_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1124_right

private def box12112_29_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1124_right 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram1134_left : Option (Grid 12) := box12112_29_gram1134_leftRows.map Grid.ofRows
private theorem box12112_29_gram1134_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1124_right 0 0 3 6 (33128308897353) false = box12112_29_gram1134_left := by decide +kernel

private def box12112_29_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1124_right 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram1134_right : Option (Grid 12) := box12112_29_gram1134_rightRows.map Grid.ofRows
private theorem box12112_29_gram1134_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1124_right 0 0 3 6 (33128308897353) true = box12112_29_gram1134_right := by decide +kernel

private def box12112_29_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1134_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_29_gram1135_run0 : Option (Grid 12) := box12112_29_gram1135_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1135_run0_eq : (box12112_29_gram1134_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_29_gram1135_run0 := by decide +kernel

private theorem box12112_29_gram1135_run : box12112_29_gram1134_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_29_gram1135_run0 :=
  box12112_29_gram1135_run0_eq

private def box12112_29_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1135_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1135_left : Option (Grid 12) := box12112_29_gram1135_leftRows.map Grid.ofRows
private theorem box12112_29_gram1135_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1135_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1135_left := by decide +kernel

private def box12112_29_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1135_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1135_right : Option (Grid 12) := box12112_29_gram1135_rightRows.map Grid.ofRows
private theorem box12112_29_gram1135_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1135_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1135_right := by decide +kernel

private theorem box12112_29_gram1136_run : box12112_29_gram1135_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1135_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1135_left

private def box12112_29_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1135_left 0 0 2 3 (98870316158220) false).map Grid.toRows)
private def box12112_29_gram1136_left : Option (Grid 12) := box12112_29_gram1136_leftRows.map Grid.ofRows
private theorem box12112_29_gram1136_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1135_left 0 0 2 3 (98870316158220) false = box12112_29_gram1136_left := by decide +kernel

private def box12112_29_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1135_left 0 0 2 3 (98870316158220) true).map Grid.toRows)
private def box12112_29_gram1136_right : Option (Grid 12) := box12112_29_gram1136_rightRows.map Grid.ofRows
private theorem box12112_29_gram1136_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1135_left 0 0 2 3 (98870316158220) true = box12112_29_gram1136_right := by decide +kernel

private def box12112_29_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1136_left.bind (run row12112Orientation.signs 12 0x619464304031432143109183936281326032927140212130))).map Grid.toRows)
private def box12112_29_gram1137_run0 : Option (Grid 12) := box12112_29_gram1137_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1137_run0_eq : (box12112_29_gram1136_left.bind (run row12112Orientation.signs 12 0x619464304031432143109183936281326032927140212130)) = box12112_29_gram1137_run0 := by decide +kernel

private theorem box12112_29_gram1137_run : box12112_29_gram1136_left.bind (run row12112Orientation.signs 12 0x619464304031432143109183936281326032927140212130) = box12112_29_gram1137_run0 :=
  box12112_29_gram1137_run0_eq

def box12112_29_gram1137 : Tree 12 := .close 12 0x619464304031432143109183936281326032927140212130
private theorem box12112_29_gram1137_checked : box12112_29_gram1137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1136_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1137_run (by decide +kernel)

private def box12112_29_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1136_right.bind (run row12112Orientation.signs 19 0x9164918393628132613264303210406340314321213043104210321042536032927140212130))).map Grid.toRows)
private def box12112_29_gram1138_run0 : Option (Grid 12) := box12112_29_gram1138_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1138_run0_eq : (box12112_29_gram1136_right.bind (run row12112Orientation.signs 19 0x9164918393628132613264303210406340314321213043104210321042536032927140212130)) = box12112_29_gram1138_run0 := by decide +kernel

private theorem box12112_29_gram1138_run : box12112_29_gram1136_right.bind (run row12112Orientation.signs 19 0x9164918393628132613264303210406340314321213043104210321042536032927140212130) = box12112_29_gram1138_run0 :=
  box12112_29_gram1138_run0_eq

def box12112_29_gram1138 : Tree 12 := .close 19 0x9164918393628132613264303210406340314321213043104210321042536032927140212130
private theorem box12112_29_gram1138_checked : box12112_29_gram1138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1136_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1138_run (by decide +kernel)

def box12112_29_gram1136 : Tree 12 := .split 0 0x0 2 3 (98870316158220) box12112_29_gram1137 box12112_29_gram1138
private theorem box12112_29_gram1136_checked : box12112_29_gram1136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1135_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1136_run box12112_29_gram1136_left_eq box12112_29_gram1136_right_eq box12112_29_gram1137_checked box12112_29_gram1138_checked

private def box12112_29_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1135_right.bind (run row12112Orientation.signs 15 0x619464838453918243214310928686328621532140214285518286528132))).map Grid.toRows)
private def box12112_29_gram1139_run0 : Option (Grid 12) := box12112_29_gram1139_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1139_run0_eq : (box12112_29_gram1135_right.bind (run row12112Orientation.signs 15 0x619464838453918243214310928686328621532140214285518286528132)) = box12112_29_gram1139_run0 := by decide +kernel

private theorem box12112_29_gram1139_run : box12112_29_gram1135_right.bind (run row12112Orientation.signs 15 0x619464838453918243214310928686328621532140214285518286528132) = box12112_29_gram1139_run0 :=
  box12112_29_gram1139_run0_eq

def box12112_29_gram1139 : Tree 12 := .close 15 0x619464838453918243214310928686328621532140214285518286528132
private theorem box12112_29_gram1139_checked : box12112_29_gram1139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1135_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1139_run (by decide +kernel)

def box12112_29_gram1135 : Tree 12 := .split 1 0x6132 2 8 (-85577842500924) box12112_29_gram1136 box12112_29_gram1139
private theorem box12112_29_gram1135_checked : box12112_29_gram1135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1134_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1135_run box12112_29_gram1135_left_eq box12112_29_gram1135_right_eq box12112_29_gram1136_checked box12112_29_gram1139_checked

private def box12112_29_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1134_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_29_gram1140_run0 : Option (Grid 12) := box12112_29_gram1140_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1140_run0_eq : (box12112_29_gram1134_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_29_gram1140_run0 := by decide +kernel

private theorem box12112_29_gram1140_run : box12112_29_gram1134_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_29_gram1140_run0 :=
  box12112_29_gram1140_run0_eq

private def box12112_29_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1140_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1140_left : Option (Grid 12) := box12112_29_gram1140_leftRows.map Grid.ofRows
private theorem box12112_29_gram1140_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1140_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1140_left := by decide +kernel

private def box12112_29_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1140_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1140_right : Option (Grid 12) := box12112_29_gram1140_rightRows.map Grid.ofRows
private theorem box12112_29_gram1140_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1140_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1140_right := by decide +kernel

private theorem box12112_29_gram1141_run : box12112_29_gram1140_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1140_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1140_left

private def box12112_29_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1140_left 0 0 2 3 (98870316158220) false).map Grid.toRows)
private def box12112_29_gram1141_left : Option (Grid 12) := box12112_29_gram1141_leftRows.map Grid.ofRows
private theorem box12112_29_gram1141_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1140_left 0 0 2 3 (98870316158220) false = box12112_29_gram1141_left := by decide +kernel

private def box12112_29_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1140_left 0 0 2 3 (98870316158220) true).map Grid.toRows)
private def box12112_29_gram1141_right : Option (Grid 12) := box12112_29_gram1141_rightRows.map Grid.ofRows
private theorem box12112_29_gram1141_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1140_left 0 0 2 3 (98870316158220) true = box12112_29_gram1141_right := by decide +kernel

private def box12112_29_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1141_left.bind (run row12112Orientation.signs 12 0x619464304031432143109183936281326032927140212130))).map Grid.toRows)
private def box12112_29_gram1142_run0 : Option (Grid 12) := box12112_29_gram1142_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1142_run0_eq : (box12112_29_gram1141_left.bind (run row12112Orientation.signs 12 0x619464304031432143109183936281326032927140212130)) = box12112_29_gram1142_run0 := by decide +kernel

private theorem box12112_29_gram1142_run : box12112_29_gram1141_left.bind (run row12112Orientation.signs 12 0x619464304031432143109183936281326032927140212130) = box12112_29_gram1142_run0 :=
  box12112_29_gram1142_run0_eq

def box12112_29_gram1142 : Tree 12 := .close 12 0x619464304031432143109183936281326032927140212130
private theorem box12112_29_gram1142_checked : box12112_29_gram1142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1141_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1142_run (by decide +kernel)

private def box12112_29_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1141_right.bind (run row12112Orientation.signs 12 0x619491839362813264304031432143106032927140212130))).map Grid.toRows)
private def box12112_29_gram1143_run0 : Option (Grid 12) := box12112_29_gram1143_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1143_run0_eq : (box12112_29_gram1141_right.bind (run row12112Orientation.signs 12 0x619491839362813264304031432143106032927140212130)) = box12112_29_gram1143_run0 := by decide +kernel

private theorem box12112_29_gram1143_run : box12112_29_gram1141_right.bind (run row12112Orientation.signs 12 0x619491839362813264304031432143106032927140212130) = box12112_29_gram1143_run0 :=
  box12112_29_gram1143_run0_eq

def box12112_29_gram1143 : Tree 12 := .close 12 0x619491839362813264304031432143106032927140212130
private theorem box12112_29_gram1143_checked : box12112_29_gram1143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1141_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1143_run (by decide +kernel)

def box12112_29_gram1141 : Tree 12 := .split 0 0x0 2 3 (98870316158220) box12112_29_gram1142 box12112_29_gram1143
private theorem box12112_29_gram1141_checked : box12112_29_gram1141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1140_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1141_run box12112_29_gram1141_left_eq box12112_29_gram1141_right_eq box12112_29_gram1142_checked box12112_29_gram1143_checked

private def box12112_29_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1140_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132))).map Grid.toRows)
private def box12112_29_gram1144_run0 : Option (Grid 12) := box12112_29_gram1144_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1144_run0_eq : (box12112_29_gram1140_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132)) = box12112_29_gram1144_run0 := by decide +kernel

private theorem box12112_29_gram1144_run : box12112_29_gram1140_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132) = box12112_29_gram1144_run0 :=
  box12112_29_gram1144_run0_eq

def box12112_29_gram1144 : Tree 12 := .close 13 0x6194918264818431432143109286863286214021428586528132
private theorem box12112_29_gram1144_checked : box12112_29_gram1144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1140_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1144_run (by decide +kernel)

def box12112_29_gram1140 : Tree 12 := .split 1 0x6132 2 8 (-85577842500924) box12112_29_gram1141 box12112_29_gram1144
private theorem box12112_29_gram1140_checked : box12112_29_gram1140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1134_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1140_run box12112_29_gram1140_left_eq box12112_29_gram1140_right_eq box12112_29_gram1141_checked box12112_29_gram1144_checked

def box12112_29_gram1134 : Tree 12 := .split 0 0x0 3 6 (33128308897353) box12112_29_gram1135 box12112_29_gram1140
private theorem box12112_29_gram1134_checked : box12112_29_gram1134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1124_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1134_run box12112_29_gram1134_left_eq box12112_29_gram1134_right_eq box12112_29_gram1135_checked box12112_29_gram1140_checked

def box12112_29_gram1124 : Tree 12 := .split 5 0x42515132516265326132 2 8 (-96827986068340) box12112_29_gram1125 box12112_29_gram1134
private theorem box12112_29_gram1124_checked : box12112_29_gram1124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1123_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1124_run box12112_29_gram1124_left_eq box12112_29_gram1124_right_eq box12112_29_gram1125_checked box12112_29_gram1134_checked

private def box12112_29_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1123_right.bind (run row12112Orientation.signs 8 0x91639362927142515132516265326132))).map Grid.toRows)
private def box12112_29_gram1145_run0 : Option (Grid 12) := box12112_29_gram1145_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1145_run0_eq : (box12112_29_gram1123_right.bind (run row12112Orientation.signs 8 0x91639362927142515132516265326132)) = box12112_29_gram1145_run0 := by decide +kernel

private theorem box12112_29_gram1145_run : box12112_29_gram1123_right.bind (run row12112Orientation.signs 8 0x91639362927142515132516265326132) = box12112_29_gram1145_run0 :=
  box12112_29_gram1145_run0_eq

private def box12112_29_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1145_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram1145_left : Option (Grid 12) := box12112_29_gram1145_leftRows.map Grid.ofRows
private theorem box12112_29_gram1145_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1145_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram1145_left := by decide +kernel

private def box12112_29_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1145_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram1145_right : Option (Grid 12) := box12112_29_gram1145_rightRows.map Grid.ofRows
private theorem box12112_29_gram1145_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1145_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram1145_right := by decide +kernel

private def box12112_29_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1145_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_29_gram1146_run0 : Option (Grid 12) := box12112_29_gram1146_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1146_run0_eq : (box12112_29_gram1145_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_29_gram1146_run0 := by decide +kernel

private theorem box12112_29_gram1146_run : box12112_29_gram1145_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_29_gram1146_run0 :=
  box12112_29_gram1146_run0_eq

private def box12112_29_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1146_run0 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram1146_left : Option (Grid 12) := box12112_29_gram1146_leftRows.map Grid.ofRows
private theorem box12112_29_gram1146_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1146_run0 0 0 3 6 (56621790610040) false = box12112_29_gram1146_left := by decide +kernel

private def box12112_29_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1146_run0 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram1146_right : Option (Grid 12) := box12112_29_gram1146_rightRows.map Grid.ofRows
private theorem box12112_29_gram1146_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1146_run0 0 0 3 6 (56621790610040) true = box12112_29_gram1146_right := by decide +kernel

private def box12112_29_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1146_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906286326032))).map Grid.toRows)
private def box12112_29_gram1147_run0 : Option (Grid 12) := box12112_29_gram1147_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1147_run0_eq : (box12112_29_gram1146_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906286326032)) = box12112_29_gram1147_run0 := by decide +kernel

private theorem box12112_29_gram1147_run : box12112_29_gram1146_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906286326032) = box12112_29_gram1147_run0 :=
  box12112_29_gram1147_run0_eq

private def box12112_29_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1147_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1147_left : Option (Grid 12) := box12112_29_gram1147_leftRows.map Grid.ofRows
private theorem box12112_29_gram1147_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1147_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram1147_left := by decide +kernel

private def box12112_29_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1147_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1147_right : Option (Grid 12) := box12112_29_gram1147_rightRows.map Grid.ofRows
private theorem box12112_29_gram1147_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1147_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram1147_right := by decide +kernel

private def box12112_29_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1147_left.bind (run row12112Orientation.signs 7 0x9721928672839183718386328132))).map Grid.toRows)
private def box12112_29_gram1148_run0 : Option (Grid 12) := box12112_29_gram1148_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1148_run0_eq : (box12112_29_gram1147_left.bind (run row12112Orientation.signs 7 0x9721928672839183718386328132)) = box12112_29_gram1148_run0 := by decide +kernel

private theorem box12112_29_gram1148_run : box12112_29_gram1147_left.bind (run row12112Orientation.signs 7 0x9721928672839183718386328132) = box12112_29_gram1148_run0 :=
  box12112_29_gram1148_run0_eq

def box12112_29_gram1148 : Tree 12 := .close 7 0x9721928672839183718386328132
private theorem box12112_29_gram1148_checked : box12112_29_gram1148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1147_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1148_run (by decide +kernel)

private theorem box12112_29_gram1149_run : box12112_29_gram1147_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1147_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1147_right

private def box12112_29_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1147_right 0 0 2 3 (98870316158220) false).map Grid.toRows)
private def box12112_29_gram1149_left : Option (Grid 12) := box12112_29_gram1149_leftRows.map Grid.ofRows
private theorem box12112_29_gram1149_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1147_right 0 0 2 3 (98870316158220) false = box12112_29_gram1149_left := by decide +kernel

private def box12112_29_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1147_right 0 0 2 3 (98870316158220) true).map Grid.toRows)
private def box12112_29_gram1149_right : Option (Grid 12) := box12112_29_gram1149_rightRows.map Grid.ofRows
private theorem box12112_29_gram1149_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1147_right 0 0 2 3 (98870316158220) true = box12112_29_gram1149_right := by decide +kernel

private def box12112_29_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1149_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143104210603240212130))).map Grid.toRows)
private def box12112_29_gram1150_run0 : Option (Grid 12) := box12112_29_gram1150_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1150_run0_eq : (box12112_29_gram1149_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143104210603240212130)) = box12112_29_gram1150_run0 := by decide +kernel

private theorem box12112_29_gram1150_run : box12112_29_gram1149_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143104210603240212130) = box12112_29_gram1150_run0 :=
  box12112_29_gram1150_run0_eq

def box12112_29_gram1150 : Tree 12 := .close 10 0x6194643040634031432143104210603240212130
private theorem box12112_29_gram1150_checked : box12112_29_gram1150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1149_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1150_run (by decide +kernel)

private def box12112_29_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1149_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130))).map Grid.toRows)
private def box12112_29_gram1151_run0 : Option (Grid 12) := box12112_29_gram1151_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1151_run0_eq : (box12112_29_gram1149_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130)) = box12112_29_gram1151_run0 := by decide +kernel

private theorem box12112_29_gram1151_run : box12112_29_gram1149_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130) = box12112_29_gram1151_run0 :=
  box12112_29_gram1151_run0_eq

def box12112_29_gram1151 : Tree 12 := .close 8 0x61946132643040314321431040212130
private theorem box12112_29_gram1151_checked : box12112_29_gram1151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1149_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1151_run (by decide +kernel)

def box12112_29_gram1149 : Tree 12 := .split 0 0x0 2 3 (98870316158220) box12112_29_gram1150 box12112_29_gram1151
private theorem box12112_29_gram1149_checked : box12112_29_gram1149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1147_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1149_run box12112_29_gram1149_left_eq box12112_29_gram1149_right_eq box12112_29_gram1150_checked box12112_29_gram1151_checked

def box12112_29_gram1147 : Tree 12 := .split 10 0x8690907170637683918386739362906286326032 2 8 (-108078129635757) box12112_29_gram1148 box12112_29_gram1149
private theorem box12112_29_gram1147_checked : box12112_29_gram1147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1146_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1147_run box12112_29_gram1147_left_eq box12112_29_gram1147_right_eq box12112_29_gram1148_checked box12112_29_gram1149_checked

private theorem box12112_29_gram1152_run : box12112_29_gram1146_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1146_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1146_right

private def box12112_29_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1146_right 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram1152_left : Option (Grid 12) := box12112_29_gram1152_leftRows.map Grid.ofRows
private theorem box12112_29_gram1152_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1146_right 0 0 2 8 (-108078129635757) false = box12112_29_gram1152_left := by decide +kernel

private def box12112_29_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1146_right 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram1152_right : Option (Grid 12) := box12112_29_gram1152_rightRows.map Grid.ofRows
private theorem box12112_29_gram1152_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1146_right 0 0 2 8 (-108078129635757) true = box12112_29_gram1152_right := by decide +kernel

private def box12112_29_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1152_left.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672839183718386328132))).map Grid.toRows)
private def box12112_29_gram1153_run0 : Option (Grid 12) := box12112_29_gram1153_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1153_run0_eq : (box12112_29_gram1152_left.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672839183718386328132)) = box12112_29_gram1153_run0 := by decide +kernel

private theorem box12112_29_gram1153_run : box12112_29_gram1152_left.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672839183718386328132) = box12112_29_gram1153_run0 :=
  box12112_29_gram1153_run0_eq

def box12112_29_gram1153 : Tree 12 := .close 13 0x8196819391838692938293629271928672839183718386328132
private theorem box12112_29_gram1153_checked : box12112_29_gram1153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1152_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1153_run (by decide +kernel)

private theorem box12112_29_gram1154_run : box12112_29_gram1152_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1152_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1152_right

private def box12112_29_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1152_right 0 0 2 3 (98870316158220) false).map Grid.toRows)
private def box12112_29_gram1154_left : Option (Grid 12) := box12112_29_gram1154_leftRows.map Grid.ofRows
private theorem box12112_29_gram1154_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1152_right 0 0 2 3 (98870316158220) false = box12112_29_gram1154_left := by decide +kernel

private def box12112_29_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1152_right 0 0 2 3 (98870316158220) true).map Grid.toRows)
private def box12112_29_gram1154_right : Option (Grid 12) := box12112_29_gram1154_rightRows.map Grid.ofRows
private theorem box12112_29_gram1154_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1152_right 0 0 2 3 (98870316158220) true = box12112_29_gram1154_right := by decide +kernel

private def box12112_29_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1154_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091626132603240212130))).map Grid.toRows)
private def box12112_29_gram1155_run0 : Option (Grid 12) := box12112_29_gram1155_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1155_run0_eq : (box12112_29_gram1154_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091626132603240212130)) = box12112_29_gram1155_run0 := by decide +kernel

private theorem box12112_29_gram1155_run : box12112_29_gram1154_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091626132603240212130) = box12112_29_gram1155_run0 :=
  box12112_29_gram1155_run0_eq

def box12112_29_gram1155 : Tree 12 := .close 10 0x6194643040314321431091626132603240212130
private theorem box12112_29_gram1155_checked : box12112_29_gram1155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1154_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1155_run (by decide +kernel)

private def box12112_29_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1154_right.bind (run row12112Orientation.signs 10 0x6194918361326430603240314321431040212130))).map Grid.toRows)
private def box12112_29_gram1156_run0 : Option (Grid 12) := box12112_29_gram1156_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1156_run0_eq : (box12112_29_gram1154_right.bind (run row12112Orientation.signs 10 0x6194918361326430603240314321431040212130)) = box12112_29_gram1156_run0 := by decide +kernel

private theorem box12112_29_gram1156_run : box12112_29_gram1154_right.bind (run row12112Orientation.signs 10 0x6194918361326430603240314321431040212130) = box12112_29_gram1156_run0 :=
  box12112_29_gram1156_run0_eq

def box12112_29_gram1156 : Tree 12 := .close 10 0x6194918361326430603240314321431040212130
private theorem box12112_29_gram1156_checked : box12112_29_gram1156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1154_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1156_run (by decide +kernel)

def box12112_29_gram1154 : Tree 12 := .split 0 0x0 2 3 (98870316158220) box12112_29_gram1155 box12112_29_gram1156
private theorem box12112_29_gram1154_checked : box12112_29_gram1154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1152_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1154_run box12112_29_gram1154_left_eq box12112_29_gram1154_right_eq box12112_29_gram1155_checked box12112_29_gram1156_checked

def box12112_29_gram1152 : Tree 12 := .split 0 0x0 2 8 (-108078129635757) box12112_29_gram1153 box12112_29_gram1154
private theorem box12112_29_gram1152_checked : box12112_29_gram1152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1146_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1152_run box12112_29_gram1152_left_eq box12112_29_gram1152_right_eq box12112_29_gram1153_checked box12112_29_gram1154_checked

def box12112_29_gram1146 : Tree 12 := .split 3 0x927172838132 3 6 (56621790610040) box12112_29_gram1147 box12112_29_gram1152
private theorem box12112_29_gram1146_checked : box12112_29_gram1146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1145_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1146_run box12112_29_gram1146_left_eq box12112_29_gram1146_right_eq box12112_29_gram1147_checked box12112_29_gram1152_checked

private theorem box12112_29_gram1157_run : box12112_29_gram1145_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1145_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1145_right

private def box12112_29_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1145_right 0 0 3 6 (56621790610040) false).map Grid.toRows)
private def box12112_29_gram1157_left : Option (Grid 12) := box12112_29_gram1157_leftRows.map Grid.ofRows
private theorem box12112_29_gram1157_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1145_right 0 0 3 6 (56621790610040) false = box12112_29_gram1157_left := by decide +kernel

private def box12112_29_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1145_right 0 0 3 6 (56621790610040) true).map Grid.toRows)
private def box12112_29_gram1157_right : Option (Grid 12) := box12112_29_gram1157_rightRows.map Grid.ofRows
private theorem box12112_29_gram1157_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1145_right 0 0 3 6 (56621790610040) true = box12112_29_gram1157_right := by decide +kernel

private def box12112_29_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1157_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_29_gram1158_run0 : Option (Grid 12) := box12112_29_gram1158_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1158_run0_eq : (box12112_29_gram1157_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_29_gram1158_run0 := by decide +kernel

private theorem box12112_29_gram1158_run : box12112_29_gram1157_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_29_gram1158_run0 :=
  box12112_29_gram1158_run0_eq

private def box12112_29_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1158_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1158_left : Option (Grid 12) := box12112_29_gram1158_leftRows.map Grid.ofRows
private theorem box12112_29_gram1158_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1158_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1158_left := by decide +kernel

private def box12112_29_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1158_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1158_right : Option (Grid 12) := box12112_29_gram1158_rightRows.map Grid.ofRows
private theorem box12112_29_gram1158_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1158_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1158_right := by decide +kernel

private theorem box12112_29_gram1159_run : box12112_29_gram1158_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1158_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1158_left

private def box12112_29_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1158_left 0 0 2 3 (98870316158220) false).map Grid.toRows)
private def box12112_29_gram1159_left : Option (Grid 12) := box12112_29_gram1159_leftRows.map Grid.ofRows
private theorem box12112_29_gram1159_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1158_left 0 0 2 3 (98870316158220) false = box12112_29_gram1159_left := by decide +kernel

private def box12112_29_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1158_left 0 0 2 3 (98870316158220) true).map Grid.toRows)
private def box12112_29_gram1159_right : Option (Grid 12) := box12112_29_gram1159_rightRows.map Grid.ofRows
private theorem box12112_29_gram1159_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1158_left 0 0 2 3 (98870316158220) true = box12112_29_gram1159_right := by decide +kernel

private def box12112_29_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1159_left.bind (run row12112Orientation.signs 11 0x61946430403143214310916261326032927140212130))).map Grid.toRows)
private def box12112_29_gram1160_run0 : Option (Grid 12) := box12112_29_gram1160_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1160_run0_eq : (box12112_29_gram1159_left.bind (run row12112Orientation.signs 11 0x61946430403143214310916261326032927140212130)) = box12112_29_gram1160_run0 := by decide +kernel

private theorem box12112_29_gram1160_run : box12112_29_gram1159_left.bind (run row12112Orientation.signs 11 0x61946430403143214310916261326032927140212130) = box12112_29_gram1160_run0 :=
  box12112_29_gram1160_run0_eq

def box12112_29_gram1160 : Tree 12 := .close 11 0x61946430403143214310916261326032927140212130
private theorem box12112_29_gram1160_checked : box12112_29_gram1160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1159_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1160_run (by decide +kernel)

private def box12112_29_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1159_right.bind (run row12112Orientation.signs 11 0x61949162613264306032403143214310927140212130))).map Grid.toRows)
private def box12112_29_gram1161_run0 : Option (Grid 12) := box12112_29_gram1161_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1161_run0_eq : (box12112_29_gram1159_right.bind (run row12112Orientation.signs 11 0x61949162613264306032403143214310927140212130)) = box12112_29_gram1161_run0 := by decide +kernel

private theorem box12112_29_gram1161_run : box12112_29_gram1159_right.bind (run row12112Orientation.signs 11 0x61949162613264306032403143214310927140212130) = box12112_29_gram1161_run0 :=
  box12112_29_gram1161_run0_eq

def box12112_29_gram1161 : Tree 12 := .close 11 0x61949162613264306032403143214310927140212130
private theorem box12112_29_gram1161_checked : box12112_29_gram1161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1159_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1161_run (by decide +kernel)

def box12112_29_gram1159 : Tree 12 := .split 0 0x0 2 3 (98870316158220) box12112_29_gram1160 box12112_29_gram1161
private theorem box12112_29_gram1159_checked : box12112_29_gram1159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1158_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1159_run box12112_29_gram1159_left_eq box12112_29_gram1159_right_eq box12112_29_gram1160_checked box12112_29_gram1161_checked

private def box12112_29_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1158_right.bind (run row12112Orientation.signs 19 0x6184846384526481428142518431432143105496958665828632862140214285518286528132))).map Grid.toRows)
private def box12112_29_gram1162_run0 : Option (Grid 12) := box12112_29_gram1162_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1162_run0_eq : (box12112_29_gram1158_right.bind (run row12112Orientation.signs 19 0x6184846384526481428142518431432143105496958665828632862140214285518286528132)) = box12112_29_gram1162_run0 := by decide +kernel

private theorem box12112_29_gram1162_run : box12112_29_gram1158_right.bind (run row12112Orientation.signs 19 0x6184846384526481428142518431432143105496958665828632862140214285518286528132) = box12112_29_gram1162_run0 :=
  box12112_29_gram1162_run0_eq

def box12112_29_gram1162 : Tree 12 := .close 19 0x6184846384526481428142518431432143105496958665828632862140214285518286528132
private theorem box12112_29_gram1162_checked : box12112_29_gram1162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1158_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1162_run (by decide +kernel)

def box12112_29_gram1158 : Tree 12 := .split 1 0x6132 2 8 (-85577842500924) box12112_29_gram1159 box12112_29_gram1162
private theorem box12112_29_gram1158_checked : box12112_29_gram1158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1157_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1158_run box12112_29_gram1158_left_eq box12112_29_gram1158_right_eq box12112_29_gram1159_checked box12112_29_gram1162_checked

private def box12112_29_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1157_right.bind (run row12112Orientation.signs 4 0x7263706376836032))).map Grid.toRows)
private def box12112_29_gram1163_run0 : Option (Grid 12) := box12112_29_gram1163_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1163_run0_eq : (box12112_29_gram1157_right.bind (run row12112Orientation.signs 4 0x7263706376836032)) = box12112_29_gram1163_run0 := by decide +kernel

private theorem box12112_29_gram1163_run : box12112_29_gram1157_right.bind (run row12112Orientation.signs 4 0x7263706376836032) = box12112_29_gram1163_run0 :=
  box12112_29_gram1163_run0_eq

private def box12112_29_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1163_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1163_left : Option (Grid 12) := box12112_29_gram1163_leftRows.map Grid.ofRows
private theorem box12112_29_gram1163_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1163_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1163_left := by decide +kernel

private def box12112_29_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1163_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1163_right : Option (Grid 12) := box12112_29_gram1163_rightRows.map Grid.ofRows
private theorem box12112_29_gram1163_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1163_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1163_right := by decide +kernel

private theorem box12112_29_gram1164_run : box12112_29_gram1163_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1163_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1163_left

private def box12112_29_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1163_left 0 0 2 3 (98870316158220) false).map Grid.toRows)
private def box12112_29_gram1164_left : Option (Grid 12) := box12112_29_gram1164_leftRows.map Grid.ofRows
private theorem box12112_29_gram1164_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1163_left 0 0 2 3 (98870316158220) false = box12112_29_gram1164_left := by decide +kernel

private def box12112_29_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1163_left 0 0 2 3 (98870316158220) true).map Grid.toRows)
private def box12112_29_gram1164_right : Option (Grid 12) := box12112_29_gram1164_rightRows.map Grid.ofRows
private theorem box12112_29_gram1164_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1163_left 0 0 2 3 (98870316158220) true = box12112_29_gram1164_right := by decide +kernel

private def box12112_29_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1164_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143109162613240212130))).map Grid.toRows)
private def box12112_29_gram1165_run0 : Option (Grid 12) := box12112_29_gram1165_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1165_run0_eq : (box12112_29_gram1164_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143109162613240212130)) = box12112_29_gram1165_run0 := by decide +kernel

private theorem box12112_29_gram1165_run : box12112_29_gram1164_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143109162613240212130) = box12112_29_gram1165_run0 :=
  box12112_29_gram1165_run0_eq

def box12112_29_gram1165 : Tree 12 := .close 10 0x6194643040634031432143109162613240212130
private theorem box12112_29_gram1165_checked : box12112_29_gram1165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1164_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1165_run (by decide +kernel)

private def box12112_29_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1164_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130))).map Grid.toRows)
private def box12112_29_gram1166_run0 : Option (Grid 12) := box12112_29_gram1166_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1166_run0_eq : (box12112_29_gram1164_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130)) = box12112_29_gram1166_run0 := by decide +kernel

private theorem box12112_29_gram1166_run : box12112_29_gram1164_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130) = box12112_29_gram1166_run0 :=
  box12112_29_gram1166_run0_eq

def box12112_29_gram1166 : Tree 12 := .close 9 0x619491626132643040314321431040212130
private theorem box12112_29_gram1166_checked : box12112_29_gram1166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1164_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1166_run (by decide +kernel)

def box12112_29_gram1164 : Tree 12 := .split 0 0x0 2 3 (98870316158220) box12112_29_gram1165 box12112_29_gram1166
private theorem box12112_29_gram1164_checked : box12112_29_gram1164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1163_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1164_run box12112_29_gram1164_left_eq box12112_29_gram1164_right_eq box12112_29_gram1165_checked box12112_29_gram1166_checked

private def box12112_29_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1163_right.bind (run row12112Orientation.signs 18 0x615464825482846242818471862165217421742042857283718381635182865281327280))).map Grid.toRows)
private def box12112_29_gram1167_run0 : Option (Grid 12) := box12112_29_gram1167_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1167_run0_eq : (box12112_29_gram1163_right.bind (run row12112Orientation.signs 18 0x615464825482846242818471862165217421742042857283718381635182865281327280)) = box12112_29_gram1167_run0 := by decide +kernel

private theorem box12112_29_gram1167_run : box12112_29_gram1163_right.bind (run row12112Orientation.signs 18 0x615464825482846242818471862165217421742042857283718381635182865281327280) = box12112_29_gram1167_run0 :=
  box12112_29_gram1167_run0_eq

def box12112_29_gram1167 : Tree 12 := .close 18 0x615464825482846242818471862165217421742042857283718381635182865281327280
private theorem box12112_29_gram1167_checked : box12112_29_gram1167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1163_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1167_run (by decide +kernel)

def box12112_29_gram1163 : Tree 12 := .split 4 0x7263706376836032 2 8 (-85577842500924) box12112_29_gram1164 box12112_29_gram1167
private theorem box12112_29_gram1163_checked : box12112_29_gram1163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1157_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1163_run box12112_29_gram1163_left_eq box12112_29_gram1163_right_eq box12112_29_gram1164_checked box12112_29_gram1167_checked

def box12112_29_gram1157 : Tree 12 := .split 0 0x0 3 6 (56621790610040) box12112_29_gram1158 box12112_29_gram1163
private theorem box12112_29_gram1157_checked : box12112_29_gram1157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1145_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1157_run box12112_29_gram1157_left_eq box12112_29_gram1157_right_eq box12112_29_gram1158_checked box12112_29_gram1163_checked

def box12112_29_gram1145 : Tree 12 := .split 8 0x91639362927142515132516265326132 2 8 (-96827986068340) box12112_29_gram1146 box12112_29_gram1157
private theorem box12112_29_gram1145_checked : box12112_29_gram1145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1123_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1145_run box12112_29_gram1145_left_eq box12112_29_gram1145_right_eq box12112_29_gram1146_checked box12112_29_gram1157_checked

def box12112_29_gram1123 : Tree 12 := .split 1 0x7283 3 6 (44875049753697) box12112_29_gram1124 box12112_29_gram1145
private theorem box12112_29_gram1123_checked : box12112_29_gram1123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1122_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1123_run box12112_29_gram1123_left_eq box12112_29_gram1123_right_eq box12112_29_gram1124_checked box12112_29_gram1145_checked

private def box12112_29_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1122_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_29_gram1168_run0 : Option (Grid 12) := box12112_29_gram1168_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1168_run0_eq : (box12112_29_gram1122_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_29_gram1168_run0 := by decide +kernel

private theorem box12112_29_gram1168_run : box12112_29_gram1122_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_29_gram1168_run0 :=
  box12112_29_gram1168_run0_eq

def box12112_29_gram1168 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_29_gram1168_checked : box12112_29_gram1168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1122_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1168_run (by decide +kernel)

def box12112_29_gram1122 : Tree 12 := .split 0 0x0 2 8 (-74327698933507) box12112_29_gram1123 box12112_29_gram1168
private theorem box12112_29_gram1122_checked : box12112_29_gram1122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1121_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1122_run box12112_29_gram1122_left_eq box12112_29_gram1122_right_eq box12112_29_gram1123_checked box12112_29_gram1168_checked

private def box12112_29_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1121_right.bind (run row12112Orientation.signs 2 0x76838673))).map Grid.toRows)
private def box12112_29_gram1169_run0 : Option (Grid 12) := box12112_29_gram1169_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1169_run0_eq : (box12112_29_gram1121_right.bind (run row12112Orientation.signs 2 0x76838673)) = box12112_29_gram1169_run0 := by decide +kernel

private theorem box12112_29_gram1169_run : box12112_29_gram1121_right.bind (run row12112Orientation.signs 2 0x76838673) = box12112_29_gram1169_run0 :=
  box12112_29_gram1169_run0_eq

private def box12112_29_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1169_run0 0 0 2 8 (-74327698933507) false).map Grid.toRows)
private def box12112_29_gram1169_left : Option (Grid 12) := box12112_29_gram1169_leftRows.map Grid.ofRows
private theorem box12112_29_gram1169_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1169_run0 0 0 2 8 (-74327698933507) false = box12112_29_gram1169_left := by decide +kernel

private def box12112_29_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1169_run0 0 0 2 8 (-74327698933507) true).map Grid.toRows)
private def box12112_29_gram1169_right : Option (Grid 12) := box12112_29_gram1169_rightRows.map Grid.ofRows
private theorem box12112_29_gram1169_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1169_run0 0 0 2 8 (-74327698933507) true = box12112_29_gram1169_right := by decide +kernel

private def box12112_29_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1169_left.bind (run row12112Orientation.signs 3 0x927172836582))).map Grid.toRows)
private def box12112_29_gram1170_run0 : Option (Grid 12) := box12112_29_gram1170_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1170_run0_eq : (box12112_29_gram1169_left.bind (run row12112Orientation.signs 3 0x927172836582)) = box12112_29_gram1170_run0 := by decide +kernel

private theorem box12112_29_gram1170_run : box12112_29_gram1169_left.bind (run row12112Orientation.signs 3 0x927172836582) = box12112_29_gram1170_run0 :=
  box12112_29_gram1170_run0_eq

private def box12112_29_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1170_run0 0 0 3 6 (91862013179071) false).map Grid.toRows)
private def box12112_29_gram1170_left : Option (Grid 12) := box12112_29_gram1170_leftRows.map Grid.ofRows
private theorem box12112_29_gram1170_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1170_run0 0 0 3 6 (91862013179071) false = box12112_29_gram1170_left := by decide +kernel

private def box12112_29_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1170_run0 0 0 3 6 (91862013179071) true).map Grid.toRows)
private def box12112_29_gram1170_right : Option (Grid 12) := box12112_29_gram1170_rightRows.map Grid.ofRows
private theorem box12112_29_gram1170_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1170_run0 0 0 3 6 (91862013179071) true = box12112_29_gram1170_right := by decide +kernel

private def box12112_29_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1170_left.bind (run row12112Orientation.signs 20 0x4210403143919362927142517263916251329271b160512076839163b06350639362653261326032))).map Grid.toRows)
private def box12112_29_gram1171_run0 : Option (Grid 12) := box12112_29_gram1171_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1171_run0_eq : (box12112_29_gram1170_left.bind (run row12112Orientation.signs 20 0x4210403143919362927142517263916251329271b160512076839163b06350639362653261326032)) = box12112_29_gram1171_run0 := by decide +kernel

private theorem box12112_29_gram1171_run : box12112_29_gram1170_left.bind (run row12112Orientation.signs 20 0x4210403143919362927142517263916251329271b160512076839163b06350639362653261326032) = box12112_29_gram1171_run0 :=
  box12112_29_gram1171_run0_eq

private def box12112_29_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1171_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram1171_left : Option (Grid 12) := box12112_29_gram1171_leftRows.map Grid.ofRows
private theorem box12112_29_gram1171_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1171_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram1171_left := by decide +kernel

private def box12112_29_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1171_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram1171_right : Option (Grid 12) := box12112_29_gram1171_rightRows.map Grid.ofRows
private theorem box12112_29_gram1171_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1171_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram1171_right := by decide +kernel

private def box12112_29_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1171_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram1172_run0 : Option (Grid 12) := box12112_29_gram1172_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1172_run0_eq : (box12112_29_gram1171_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram1172_run0 := by decide +kernel

private theorem box12112_29_gram1172_run : box12112_29_gram1171_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram1172_run0 :=
  box12112_29_gram1172_run0_eq

private def box12112_29_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1172_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram1172_left : Option (Grid 12) := box12112_29_gram1172_leftRows.map Grid.ofRows
private theorem box12112_29_gram1172_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1172_run0 0 0 3 6 (80115272322727) false = box12112_29_gram1172_left := by decide +kernel

private def box12112_29_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1172_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram1172_right : Option (Grid 12) := box12112_29_gram1172_rightRows.map Grid.ofRows
private theorem box12112_29_gram1172_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1172_run0 0 0 3 6 (80115272322727) true = box12112_29_gram1172_right := by decide +kernel

private def box12112_29_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1172_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b432643242614031432164304230b3876194b263426340314321b8606430423040314321b06343919362916261326032))).map Grid.toRows)
private def box12112_29_gram1173_run0 : Option (Grid 12) := box12112_29_gram1173_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1173_run0_eq : (box12112_29_gram1172_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b432643242614031432164304230b3876194b263426340314321b8606430423040314321b06343919362916261326032)) = box12112_29_gram1173_run0 := by decide +kernel

private def box12112_29_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1173_run0.bind (run row12112Orientation.signs 12 0xb172b142b432b2614261326143214230b387b1a4a1946194))).map Grid.toRows)
private def box12112_29_gram1173_run32 : Option (Grid 12) := box12112_29_gram1173_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1173_run32_eq : (box12112_29_gram1173_run0.bind (run row12112Orientation.signs 12 0xb172b142b432b2614261326143214230b387b1a4a1946194)) = box12112_29_gram1173_run32 := by decide +kernel

private theorem box12112_29_gram1173_run : box12112_29_gram1172_left.bind (run row12112Orientation.signs 44 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b432643242614031432164304230b3876194b263426340314321b8606430423040314321b06343919362916261326032) = box12112_29_gram1173_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b432643242614031432164304230b3876194b263426340314321b8606430423040314321b06343919362916261326032 box12112_29_gram1173_run0_eq (box12112_29_gram1173_run32_eq)

def box12112_29_gram1173 : Tree 12 := .close 44 0xb172b142b432b2614261326143214230b387b1a4a1946194a9649164b873b463b172b342a142a632b432643242614031432164304230b3876194b263426340314321b8606430423040314321b06343919362916261326032
private theorem box12112_29_gram1173_checked : box12112_29_gram1173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1172_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1173_run (by decide +kernel)

private def box12112_29_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1172_right.bind (run row12112Orientation.signs 32 0x61b7619471b2b172b142b432b26142617621432164304230b1a4a1946194916442634063b172a142b4324031432164304230b2634063403143214230b3874031432143917683b86393629162))).map Grid.toRows)
private def box12112_29_gram1174_run0 : Option (Grid 12) := box12112_29_gram1174_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1174_run0_eq : (box12112_29_gram1172_right.bind (run row12112Orientation.signs 32 0x61b7619471b2b172b142b432b26142617621432164304230b1a4a1946194916442634063b172a142b4324031432164304230b2634063403143214230b3874031432143917683b86393629162)) = box12112_29_gram1174_run0 := by decide +kernel

private def box12112_29_gram1174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1174_run0.bind (run row12112Orientation.signs 6 0x61b7619471b2b172b142b432))).map Grid.toRows)
private def box12112_29_gram1174_run32 : Option (Grid 12) := box12112_29_gram1174_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1174_run32_eq : (box12112_29_gram1174_run0.bind (run row12112Orientation.signs 6 0x61b7619471b2b172b142b432)) = box12112_29_gram1174_run32 := by decide +kernel

private theorem box12112_29_gram1174_run : box12112_29_gram1172_right.bind (run row12112Orientation.signs 38 0x61b7619471b2b172b142b432b26142617621432164304230b1a4a1946194916442634063b172a142b4324031432164304230b2634063403143214230b3874031432143917683b86393629162) = box12112_29_gram1174_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61b7619471b2b172b142b432b26142617621432164304230b1a4a1946194916442634063b172a142b4324031432164304230b2634063403143214230b3874031432143917683b86393629162 box12112_29_gram1174_run0_eq (box12112_29_gram1174_run32_eq)

def box12112_29_gram1174 : Tree 12 := .close 38 0x61b7619471b2b172b142b432b26142617621432164304230b1a4a1946194916442634063b172a142b4324031432164304230b2634063403143214230b3874031432143917683b86393629162
private theorem box12112_29_gram1174_checked : box12112_29_gram1174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1172_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1174_run (by decide +kernel)

def box12112_29_gram1172 : Tree 12 := .split 1 0x7283 3 6 (80115272322727) box12112_29_gram1173 box12112_29_gram1174
private theorem box12112_29_gram1172_checked : box12112_29_gram1172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1171_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1172_run box12112_29_gram1172_left_eq box12112_29_gram1172_right_eq box12112_29_gram1173_checked box12112_29_gram1174_checked

private def box12112_29_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1171_right.bind (run row12112Orientation.signs 2 0x40214285))).map Grid.toRows)
private def box12112_29_gram1175_run0 : Option (Grid 12) := box12112_29_gram1175_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1175_run0_eq : (box12112_29_gram1171_right.bind (run row12112Orientation.signs 2 0x40214285)) = box12112_29_gram1175_run0 := by decide +kernel

private theorem box12112_29_gram1175_run : box12112_29_gram1171_right.bind (run row12112Orientation.signs 2 0x40214285) = box12112_29_gram1175_run0 :=
  box12112_29_gram1175_run0_eq

private def box12112_29_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1175_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram1175_left : Option (Grid 12) := box12112_29_gram1175_leftRows.map Grid.ofRows
private theorem box12112_29_gram1175_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1175_run0 0 0 3 6 (80115272322727) false = box12112_29_gram1175_left := by decide +kernel

private def box12112_29_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1175_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram1175_right : Option (Grid 12) := box12112_29_gram1175_rightRows.map Grid.ofRows
private theorem box12112_29_gram1175_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1175_run0 0 0 3 6 (80115272322727) true = box12112_29_gram1175_right := by decide +kernel

private def box12112_29_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1175_left.bind (run row12112Orientation.signs 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032))).map Grid.toRows)
private def box12112_29_gram1176_run0 : Option (Grid 12) := box12112_29_gram1176_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1176_run0_eq : (box12112_29_gram1175_left.bind (run row12112Orientation.signs 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032)) = box12112_29_gram1176_run0 := by decide +kernel

private theorem box12112_29_gram1176_run : box12112_29_gram1175_left.bind (run row12112Orientation.signs 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032) = box12112_29_gram1176_run0 :=
  box12112_29_gram1176_run0_eq

def box12112_29_gram1176 : Tree 12 := .close 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032
private theorem box12112_29_gram1176_checked : box12112_29_gram1176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1175_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1176_run (by decide +kernel)

private def box12112_29_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1175_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261426143214230b387b1a4a19461949164a954b873b463426395825482b472b172b342a142b43292614031742143216430423061947483b2634263406384534031432164304230b387b863403143217280b387b8637263706343919271b3877683b863916261326032))).map Grid.toRows)
private def box12112_29_gram1177_run0 : Option (Grid 12) := box12112_29_gram1177_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1177_run0_eq : (box12112_29_gram1175_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261426143214230b387b1a4a19461949164a954b873b463426395825482b472b172b342a142b43292614031742143216430423061947483b2634263406384534031432164304230b387b863403143217280b387b8637263706343919271b3877683b863916261326032)) = box12112_29_gram1177_run0 := by decide +kernel

private def box12112_29_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1177_run0.bind (run row12112Orientation.signs 24 0xb172b142b432b261426143214230b387b1a4a19461949164a954b873b463426395825482b472b172b342a142b4329261))).map Grid.toRows)
private def box12112_29_gram1177_run32 : Option (Grid 12) := box12112_29_gram1177_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1177_run32_eq : (box12112_29_gram1177_run0.bind (run row12112Orientation.signs 24 0xb172b142b432b261426143214230b387b1a4a19461949164a954b873b463426395825482b472b172b342a142b4329261)) = box12112_29_gram1177_run32 := by decide +kernel

private theorem box12112_29_gram1177_run : box12112_29_gram1175_right.bind (run row12112Orientation.signs 56 0xb172b142b432b261426143214230b387b1a4a19461949164a954b873b463426395825482b472b172b342a142b43292614031742143216430423061947483b2634263406384534031432164304230b387b863403143217280b387b8637263706343919271b3877683b863916261326032) = box12112_29_gram1177_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb172b142b432b261426143214230b387b1a4a19461949164a954b873b463426395825482b472b172b342a142b43292614031742143216430423061947483b2634263406384534031432164304230b387b863403143217280b387b8637263706343919271b3877683b863916261326032 box12112_29_gram1177_run0_eq (box12112_29_gram1177_run32_eq)

def box12112_29_gram1177 : Tree 12 := .close 56 0xb172b142b432b261426143214230b387b1a4a19461949164a954b873b463426395825482b472b172b342a142b43292614031742143216430423061947483b2634263406384534031432164304230b387b863403143217280b387b8637263706343919271b3877683b863916261326032
private theorem box12112_29_gram1177_checked : box12112_29_gram1177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1175_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1177_run (by decide +kernel)

def box12112_29_gram1175 : Tree 12 := .split 2 0x40214285 3 6 (80115272322727) box12112_29_gram1176 box12112_29_gram1177
private theorem box12112_29_gram1175_checked : box12112_29_gram1175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1171_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1175_run box12112_29_gram1175_left_eq box12112_29_gram1175_right_eq box12112_29_gram1176_checked box12112_29_gram1177_checked

def box12112_29_gram1171 : Tree 12 := .split 20 0x4210403143919362927142517263916251329271b160512076839163b06350639362653261326032 2 8 (-96827986068340) box12112_29_gram1172 box12112_29_gram1175
private theorem box12112_29_gram1171_checked : box12112_29_gram1171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1170_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1171_run box12112_29_gram1171_left_eq box12112_29_gram1171_right_eq box12112_29_gram1172_checked box12112_29_gram1175_checked

private def box12112_29_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1170_right.bind (run row12112Orientation.signs 32 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387b863b263403143214210b387b863439142514031b387a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032))).map Grid.toRows)
private def box12112_29_gram1178_run0 : Option (Grid 12) := box12112_29_gram1178_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1178_run0_eq : (box12112_29_gram1170_right.bind (run row12112Orientation.signs 32 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387b863b263403143214210b387b863439142514031b387a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032)) = box12112_29_gram1178_run0 := by decide +kernel

private def box12112_29_gram1178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1178_run0.bind (run row12112Orientation.signs 32 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387))).map Grid.toRows)
private def box12112_29_gram1178_run32 : Option (Grid 12) := box12112_29_gram1178_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1178_run32_eq : (box12112_29_gram1178_run0.bind (run row12112Orientation.signs 32 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387)) = box12112_29_gram1178_run32 := by decide +kernel

private def box12112_29_gram1178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1178_run32.bind (run row12112Orientation.signs 25 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b4214321))).map Grid.toRows)
private def box12112_29_gram1178_run64 : Option (Grid 12) := box12112_29_gram1178_run64Rows.map Grid.ofRows
private theorem box12112_29_gram1178_run64_eq : (box12112_29_gram1178_run32.bind (run row12112Orientation.signs 25 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b4214321)) = box12112_29_gram1178_run64 := by decide +kernel

private theorem box12112_29_gram1178_run : box12112_29_gram1170_right.bind (run row12112Orientation.signs 89 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387b863b263403143214210b387b863439142514031b387a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032) = box12112_29_gram1178_run64 :=
  run_from_eq row12112Orientation.signs 32 57 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387b863b263403143214210b387b863439142514031b387a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032 box12112_29_gram1178_run0_eq (run_from_eq row12112Orientation.signs 32 25 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387 box12112_29_gram1178_run32_eq (box12112_29_gram1178_run64_eq))

def box12112_29_gram1178 : Tree 12 := .close 89 0x724142b7b26374b272b1b271b261b4217421b3214230b38742967483b873b2638453b172b342b1426432b2614031b42143214230b3874296b1a4b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230b387b863b263403143214210b387b863439142514031b387a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032
private theorem box12112_29_gram1178_checked : box12112_29_gram1178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1170_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1178_run (by decide +kernel)

def box12112_29_gram1170 : Tree 12 := .split 3 0x927172836582 3 6 (91862013179071) box12112_29_gram1171 box12112_29_gram1178
private theorem box12112_29_gram1170_checked : box12112_29_gram1170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1169_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1170_run box12112_29_gram1170_left_eq box12112_29_gram1170_right_eq box12112_29_gram1171_checked box12112_29_gram1178_checked

private def box12112_29_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1169_right.bind (run row12112Orientation.signs 4 0x8621618361828132))).map Grid.toRows)
private def box12112_29_gram1179_run0 : Option (Grid 12) := box12112_29_gram1179_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1179_run0_eq : (box12112_29_gram1169_right.bind (run row12112Orientation.signs 4 0x8621618361828132)) = box12112_29_gram1179_run0 := by decide +kernel

private theorem box12112_29_gram1179_run : box12112_29_gram1169_right.bind (run row12112Orientation.signs 4 0x8621618361828132) = box12112_29_gram1179_run0 :=
  box12112_29_gram1179_run0_eq

def box12112_29_gram1179 : Tree 12 := .close 4 0x8621618361828132
private theorem box12112_29_gram1179_checked : box12112_29_gram1179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1169_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1179_run (by decide +kernel)

def box12112_29_gram1169 : Tree 12 := .split 2 0x76838673 2 8 (-74327698933507) box12112_29_gram1170 box12112_29_gram1179
private theorem box12112_29_gram1169_checked : box12112_29_gram1169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1121_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1169_run box12112_29_gram1169_left_eq box12112_29_gram1169_right_eq box12112_29_gram1170_checked box12112_29_gram1179_checked

def box12112_29_gram1121 : Tree 12 := .split 15 0x213042103210213032102130321021303210213061203210603272302130 3 6 (68368531466384) box12112_29_gram1122 box12112_29_gram1169
theorem box12112_29_gram1121_checked : box12112_29_gram1121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram961_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1121_run box12112_29_gram1121_left_eq box12112_29_gram1121_right_eq box12112_29_gram1122_checked box12112_29_gram1169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
