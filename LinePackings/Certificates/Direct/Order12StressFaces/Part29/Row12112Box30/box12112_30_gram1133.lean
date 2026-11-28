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
private def box12112_30_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram963_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210603272302130))).map Grid.toRows)
private def box12112_30_gram1133_run0 : Option (Grid 12) := box12112_30_gram1133_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1133_run0_eq : (box12112_30_gram963_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210603272302130)) = box12112_30_gram1133_run0 := by decide +kernel

private theorem box12112_30_gram1133_run : box12112_30_gram963_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213061203210603272302130) = box12112_30_gram1133_run0 :=
  box12112_30_gram1133_run0_eq

private def box12112_30_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1133_run0 0 0 3 6 (68734951703814) false).map Grid.toRows)
private def box12112_30_gram1133_left : Option (Grid 12) := box12112_30_gram1133_leftRows.map Grid.ofRows
private theorem box12112_30_gram1133_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1133_run0 0 0 3 6 (68734951703814) false = box12112_30_gram1133_left := by decide +kernel

private def box12112_30_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1133_run0 0 0 3 6 (68734951703814) true).map Grid.toRows)
private def box12112_30_gram1133_right : Option (Grid 12) := box12112_30_gram1133_rightRows.map Grid.ofRows
private theorem box12112_30_gram1133_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1133_run0 0 0 3 6 (68734951703814) true = box12112_30_gram1133_right := by decide +kernel

private theorem box12112_30_gram1134_run : box12112_30_gram1133_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1133_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1133_left

private def box12112_30_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1133_left 0 0 2 8 (-74785813889195) false).map Grid.toRows)
private def box12112_30_gram1134_left : Option (Grid 12) := box12112_30_gram1134_leftRows.map Grid.ofRows
private theorem box12112_30_gram1134_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1133_left 0 0 2 8 (-74785813889195) false = box12112_30_gram1134_left := by decide +kernel

private def box12112_30_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1133_left 0 0 2 8 (-74785813889195) true).map Grid.toRows)
private def box12112_30_gram1134_right : Option (Grid 12) := box12112_30_gram1134_rightRows.map Grid.ofRows
private theorem box12112_30_gram1134_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1133_left 0 0 2 8 (-74785813889195) true = box12112_30_gram1134_right := by decide +kernel

private def box12112_30_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1134_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_30_gram1135_run0 : Option (Grid 12) := box12112_30_gram1135_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1135_run0_eq : (box12112_30_gram1134_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_30_gram1135_run0 := by decide +kernel

private theorem box12112_30_gram1135_run : box12112_30_gram1134_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_30_gram1135_run0 :=
  box12112_30_gram1135_run0_eq

private def box12112_30_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1135_run0 0 0 3 6 (45271753705121) false).map Grid.toRows)
private def box12112_30_gram1135_left : Option (Grid 12) := box12112_30_gram1135_leftRows.map Grid.ofRows
private theorem box12112_30_gram1135_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1135_run0 0 0 3 6 (45271753705121) false = box12112_30_gram1135_left := by decide +kernel

private def box12112_30_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1135_run0 0 0 3 6 (45271753705121) true).map Grid.toRows)
private def box12112_30_gram1135_right : Option (Grid 12) := box12112_30_gram1135_rightRows.map Grid.ofRows
private theorem box12112_30_gram1135_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1135_run0 0 0 3 6 (45271753705121) true = box12112_30_gram1135_right := by decide +kernel

private def box12112_30_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1135_left.bind (run row12112Orientation.signs 4 0x5132516265326132))).map Grid.toRows)
private def box12112_30_gram1136_run0 : Option (Grid 12) := box12112_30_gram1136_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1136_run0_eq : (box12112_30_gram1135_left.bind (run row12112Orientation.signs 4 0x5132516265326132)) = box12112_30_gram1136_run0 := by decide +kernel

private theorem box12112_30_gram1136_run : box12112_30_gram1135_left.bind (run row12112Orientation.signs 4 0x5132516265326132) = box12112_30_gram1136_run0 :=
  box12112_30_gram1136_run0_eq

private def box12112_30_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1136_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram1136_left : Option (Grid 12) := box12112_30_gram1136_leftRows.map Grid.ofRows
private theorem box12112_30_gram1136_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1136_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram1136_left := by decide +kernel

private def box12112_30_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1136_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram1136_right : Option (Grid 12) := box12112_30_gram1136_rightRows.map Grid.ofRows
private theorem box12112_30_gram1136_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1136_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram1136_right := by decide +kernel

private def box12112_30_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1136_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_30_gram1137_run0 : Option (Grid 12) := box12112_30_gram1137_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1137_run0_eq : (box12112_30_gram1136_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_30_gram1137_run0 := by decide +kernel

private theorem box12112_30_gram1137_run : box12112_30_gram1136_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_30_gram1137_run0 :=
  box12112_30_gram1137_run0_eq

private def box12112_30_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1137_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram1137_left : Option (Grid 12) := box12112_30_gram1137_leftRows.map Grid.ofRows
private theorem box12112_30_gram1137_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1137_run0 0 0 3 6 (33540154705774) false = box12112_30_gram1137_left := by decide +kernel

private def box12112_30_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1137_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram1137_right : Option (Grid 12) := box12112_30_gram1137_rightRows.map Grid.ofRows
private theorem box12112_30_gram1137_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1137_run0 0 0 3 6 (33540154705774) true = box12112_30_gram1137_right := by decide +kernel

private def box12112_30_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1137_left.bind (run row12112Orientation.signs 4 0x8673936286326032))).map Grid.toRows)
private def box12112_30_gram1138_run0 : Option (Grid 12) := box12112_30_gram1138_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1138_run0_eq : (box12112_30_gram1137_left.bind (run row12112Orientation.signs 4 0x8673936286326032)) = box12112_30_gram1138_run0 := by decide +kernel

private theorem box12112_30_gram1138_run : box12112_30_gram1137_left.bind (run row12112Orientation.signs 4 0x8673936286326032) = box12112_30_gram1138_run0 :=
  box12112_30_gram1138_run0_eq

private def box12112_30_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1138_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1138_left : Option (Grid 12) := box12112_30_gram1138_leftRows.map Grid.ofRows
private theorem box12112_30_gram1138_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1138_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1138_left := by decide +kernel

private def box12112_30_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1138_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1138_right : Option (Grid 12) := box12112_30_gram1138_rightRows.map Grid.ofRows
private theorem box12112_30_gram1138_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1138_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1138_right := by decide +kernel

private def box12112_30_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1138_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram1139_run0 : Option (Grid 12) := box12112_30_gram1139_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1139_run0_eq : (box12112_30_gram1138_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram1139_run0 := by decide +kernel

private theorem box12112_30_gram1139_run : box12112_30_gram1138_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram1139_run0 :=
  box12112_30_gram1139_run0_eq

def box12112_30_gram1139 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram1139_checked : box12112_30_gram1139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1138_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1139_run (by decide +kernel)

private def box12112_30_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1138_right.bind (run row12112Orientation.signs 13 0x6194643040314321439191839382936292714251928691838132))).map Grid.toRows)
private def box12112_30_gram1140_run0 : Option (Grid 12) := box12112_30_gram1140_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1140_run0_eq : (box12112_30_gram1138_right.bind (run row12112Orientation.signs 13 0x6194643040314321439191839382936292714251928691838132)) = box12112_30_gram1140_run0 := by decide +kernel

private theorem box12112_30_gram1140_run : box12112_30_gram1138_right.bind (run row12112Orientation.signs 13 0x6194643040314321439191839382936292714251928691838132) = box12112_30_gram1140_run0 :=
  box12112_30_gram1140_run0_eq

def box12112_30_gram1140 : Tree 12 := .close 13 0x6194643040314321439191839382936292714251928691838132
private theorem box12112_30_gram1140_checked : box12112_30_gram1140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1138_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1140_run (by decide +kernel)

def box12112_30_gram1138 : Tree 12 := .split 4 0x8673936286326032 2 8 (-108467895340889) box12112_30_gram1139 box12112_30_gram1140
private theorem box12112_30_gram1138_checked : box12112_30_gram1138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1137_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1138_run box12112_30_gram1138_left_eq box12112_30_gram1138_right_eq box12112_30_gram1139_checked box12112_30_gram1140_checked

private def box12112_30_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1137_right.bind (run row12112Orientation.signs 6 0x706376838673936290626032))).map Grid.toRows)
private def box12112_30_gram1141_run0 : Option (Grid 12) := box12112_30_gram1141_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1141_run0_eq : (box12112_30_gram1137_right.bind (run row12112Orientation.signs 6 0x706376838673936290626032)) = box12112_30_gram1141_run0 := by decide +kernel

private theorem box12112_30_gram1141_run : box12112_30_gram1137_right.bind (run row12112Orientation.signs 6 0x706376838673936290626032) = box12112_30_gram1141_run0 :=
  box12112_30_gram1141_run0_eq

private def box12112_30_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1141_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1141_left : Option (Grid 12) := box12112_30_gram1141_leftRows.map Grid.ofRows
private theorem box12112_30_gram1141_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1141_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1141_left := by decide +kernel

private def box12112_30_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1141_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1141_right : Option (Grid 12) := box12112_30_gram1141_rightRows.map Grid.ofRows
private theorem box12112_30_gram1141_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1141_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1141_right := by decide +kernel

private def box12112_30_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1141_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram1142_run0 : Option (Grid 12) := box12112_30_gram1142_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1142_run0_eq : (box12112_30_gram1141_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram1142_run0 := by decide +kernel

private theorem box12112_30_gram1142_run : box12112_30_gram1141_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram1142_run0 :=
  box12112_30_gram1142_run0_eq

def box12112_30_gram1142 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram1142_checked : box12112_30_gram1142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1141_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1142_run (by decide +kernel)

private def box12112_30_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1141_right.bind (run row12112Orientation.signs 5 0x86909071425191838132))).map Grid.toRows)
private def box12112_30_gram1143_run0 : Option (Grid 12) := box12112_30_gram1143_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1143_run0_eq : (box12112_30_gram1141_right.bind (run row12112Orientation.signs 5 0x86909071425191838132)) = box12112_30_gram1143_run0 := by decide +kernel

private theorem box12112_30_gram1143_run : box12112_30_gram1141_right.bind (run row12112Orientation.signs 5 0x86909071425191838132) = box12112_30_gram1143_run0 :=
  box12112_30_gram1143_run0_eq

private def box12112_30_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1143_run0 0 0 2 3 (99254695944712) false).map Grid.toRows)
private def box12112_30_gram1143_left : Option (Grid 12) := box12112_30_gram1143_leftRows.map Grid.ofRows
private theorem box12112_30_gram1143_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1143_run0 0 0 2 3 (99254695944712) false = box12112_30_gram1143_left := by decide +kernel

private def box12112_30_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1143_run0 0 0 2 3 (99254695944712) true).map Grid.toRows)
private def box12112_30_gram1143_right : Option (Grid 12) := box12112_30_gram1143_rightRows.map Grid.ofRows
private theorem box12112_30_gram1143_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1143_run0 0 0 2 3 (99254695944712) true = box12112_30_gram1143_right := by decide +kernel

private def box12112_30_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1143_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130))).map Grid.toRows)
private def box12112_30_gram1144_run0 : Option (Grid 12) := box12112_30_gram1144_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1144_run0_eq : (box12112_30_gram1143_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130)) = box12112_30_gram1144_run0 := by decide +kernel

private theorem box12112_30_gram1144_run : box12112_30_gram1143_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130) = box12112_30_gram1144_run0 :=
  box12112_30_gram1144_run0_eq

def box12112_30_gram1144 : Tree 12 := .close 7 0x6194643040314321431040212130
private theorem box12112_30_gram1144_checked : box12112_30_gram1144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1143_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1144_run (by decide +kernel)

private def box12112_30_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1143_right.bind (run row12112Orientation.signs 14 0x91838163869293629271819692867283918371838632813261322130))).map Grid.toRows)
private def box12112_30_gram1145_run0 : Option (Grid 12) := box12112_30_gram1145_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1145_run0_eq : (box12112_30_gram1143_right.bind (run row12112Orientation.signs 14 0x91838163869293629271819692867283918371838632813261322130)) = box12112_30_gram1145_run0 := by decide +kernel

private theorem box12112_30_gram1145_run : box12112_30_gram1143_right.bind (run row12112Orientation.signs 14 0x91838163869293629271819692867283918371838632813261322130) = box12112_30_gram1145_run0 :=
  box12112_30_gram1145_run0_eq

def box12112_30_gram1145 : Tree 12 := .close 14 0x91838163869293629271819692867283918371838632813261322130
private theorem box12112_30_gram1145_checked : box12112_30_gram1145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1143_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1145_run (by decide +kernel)

def box12112_30_gram1143 : Tree 12 := .split 5 0x86909071425191838132 2 3 (99254695944712) box12112_30_gram1144 box12112_30_gram1145
private theorem box12112_30_gram1143_checked : box12112_30_gram1143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1141_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1143_run box12112_30_gram1143_left_eq box12112_30_gram1143_right_eq box12112_30_gram1144_checked box12112_30_gram1145_checked

def box12112_30_gram1141 : Tree 12 := .split 6 0x706376838673936290626032 2 8 (-108467895340889) box12112_30_gram1142 box12112_30_gram1143
private theorem box12112_30_gram1141_checked : box12112_30_gram1141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1137_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1141_run box12112_30_gram1141_left_eq box12112_30_gram1141_right_eq box12112_30_gram1142_checked box12112_30_gram1143_checked

def box12112_30_gram1137 : Tree 12 := .split 3 0x927172838632 3 6 (33540154705774) box12112_30_gram1138 box12112_30_gram1141
private theorem box12112_30_gram1137_checked : box12112_30_gram1137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1136_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1137_run box12112_30_gram1137_left_eq box12112_30_gram1137_right_eq box12112_30_gram1138_checked box12112_30_gram1141_checked

private def box12112_30_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1136_right.bind (run row12112Orientation.signs 2 0x40214285))).map Grid.toRows)
private def box12112_30_gram1146_run0 : Option (Grid 12) := box12112_30_gram1146_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1146_run0_eq : (box12112_30_gram1136_right.bind (run row12112Orientation.signs 2 0x40214285)) = box12112_30_gram1146_run0 := by decide +kernel

private theorem box12112_30_gram1146_run : box12112_30_gram1136_right.bind (run row12112Orientation.signs 2 0x40214285) = box12112_30_gram1146_run0 :=
  box12112_30_gram1146_run0_eq

private def box12112_30_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1146_run0 0 0 3 6 (33540154705774) false).map Grid.toRows)
private def box12112_30_gram1146_left : Option (Grid 12) := box12112_30_gram1146_leftRows.map Grid.ofRows
private theorem box12112_30_gram1146_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1146_run0 0 0 3 6 (33540154705774) false = box12112_30_gram1146_left := by decide +kernel

private def box12112_30_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1146_run0 0 0 3 6 (33540154705774) true).map Grid.toRows)
private def box12112_30_gram1146_right : Option (Grid 12) := box12112_30_gram1146_rightRows.map Grid.ofRows
private theorem box12112_30_gram1146_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1146_run0 0 0 3 6 (33540154705774) true = box12112_30_gram1146_right := by decide +kernel

private def box12112_30_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1146_left.bind (run row12112Orientation.signs 7 0x4310916393629271403143106132))).map Grid.toRows)
private def box12112_30_gram1147_run0 : Option (Grid 12) := box12112_30_gram1147_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1147_run0_eq : (box12112_30_gram1146_left.bind (run row12112Orientation.signs 7 0x4310916393629271403143106132)) = box12112_30_gram1147_run0 := by decide +kernel

private theorem box12112_30_gram1147_run : box12112_30_gram1146_left.bind (run row12112Orientation.signs 7 0x4310916393629271403143106132) = box12112_30_gram1147_run0 :=
  box12112_30_gram1147_run0_eq

private def box12112_30_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1147_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1147_left : Option (Grid 12) := box12112_30_gram1147_leftRows.map Grid.ofRows
private theorem box12112_30_gram1147_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1147_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1147_left := by decide +kernel

private def box12112_30_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1147_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1147_right : Option (Grid 12) := box12112_30_gram1147_rightRows.map Grid.ofRows
private theorem box12112_30_gram1147_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1147_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1147_right := by decide +kernel

private theorem box12112_30_gram1148_run : box12112_30_gram1147_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1147_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1147_left

private def box12112_30_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1147_left 0 0 2 3 (99254695944712) false).map Grid.toRows)
private def box12112_30_gram1148_left : Option (Grid 12) := box12112_30_gram1148_leftRows.map Grid.ofRows
private theorem box12112_30_gram1148_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1147_left 0 0 2 3 (99254695944712) false = box12112_30_gram1148_left := by decide +kernel

private def box12112_30_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1147_left 0 0 2 3 (99254695944712) true).map Grid.toRows)
private def box12112_30_gram1148_right : Option (Grid 12) := box12112_30_gram1148_rightRows.map Grid.ofRows
private theorem box12112_30_gram1148_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1147_left 0 0 2 3 (99254695944712) true = box12112_30_gram1148_right := by decide +kernel

private def box12112_30_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1148_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130))).map Grid.toRows)
private def box12112_30_gram1149_run0 : Option (Grid 12) := box12112_30_gram1149_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1149_run0_eq : (box12112_30_gram1148_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130)) = box12112_30_gram1149_run0 := by decide +kernel

private theorem box12112_30_gram1149_run : box12112_30_gram1148_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130) = box12112_30_gram1149_run0 :=
  box12112_30_gram1149_run0_eq

def box12112_30_gram1149 : Tree 12 := .close 8 0x61946430403143214310603240212130
private theorem box12112_30_gram1149_checked : box12112_30_gram1149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1148_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1149_run (by decide +kernel)

private def box12112_30_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1148_right.bind (run row12112Orientation.signs 16 0x9164918381639362863264306132603240314321213043104210321040212130))).map Grid.toRows)
private def box12112_30_gram1150_run0 : Option (Grid 12) := box12112_30_gram1150_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1150_run0_eq : (box12112_30_gram1148_right.bind (run row12112Orientation.signs 16 0x9164918381639362863264306132603240314321213043104210321040212130)) = box12112_30_gram1150_run0 := by decide +kernel

private theorem box12112_30_gram1150_run : box12112_30_gram1148_right.bind (run row12112Orientation.signs 16 0x9164918381639362863264306132603240314321213043104210321040212130) = box12112_30_gram1150_run0 :=
  box12112_30_gram1150_run0_eq

def box12112_30_gram1150 : Tree 12 := .close 16 0x9164918381639362863264306132603240314321213043104210321040212130
private theorem box12112_30_gram1150_checked : box12112_30_gram1150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1148_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1150_run (by decide +kernel)

def box12112_30_gram1148 : Tree 12 := .split 0 0x0 2 3 (99254695944712) box12112_30_gram1149 box12112_30_gram1150
private theorem box12112_30_gram1148_checked : box12112_30_gram1148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1147_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1148_run box12112_30_gram1148_left_eq box12112_30_gram1148_right_eq box12112_30_gram1149_checked box12112_30_gram1150_checked

private def box12112_30_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1147_right.bind (run row12112Orientation.signs 12 0x619464838453863286215321432142859182518286528132))).map Grid.toRows)
private def box12112_30_gram1151_run0 : Option (Grid 12) := box12112_30_gram1151_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1151_run0_eq : (box12112_30_gram1147_right.bind (run row12112Orientation.signs 12 0x619464838453863286215321432142859182518286528132)) = box12112_30_gram1151_run0 := by decide +kernel

private theorem box12112_30_gram1151_run : box12112_30_gram1147_right.bind (run row12112Orientation.signs 12 0x619464838453863286215321432142859182518286528132) = box12112_30_gram1151_run0 :=
  box12112_30_gram1151_run0_eq

def box12112_30_gram1151 : Tree 12 := .close 12 0x619464838453863286215321432142859182518286528132
private theorem box12112_30_gram1151_checked : box12112_30_gram1151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1147_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1151_run (by decide +kernel)

def box12112_30_gram1147 : Tree 12 := .split 7 0x4310916393629271403143106132 2 8 (-86013174373093) box12112_30_gram1148 box12112_30_gram1151
private theorem box12112_30_gram1147_checked : box12112_30_gram1147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1146_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1147_run box12112_30_gram1147_left_eq box12112_30_gram1147_right_eq box12112_30_gram1148_checked box12112_30_gram1151_checked

private def box12112_30_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1146_right.bind (run row12112Orientation.signs 6 0x431091639271403143106132))).map Grid.toRows)
private def box12112_30_gram1152_run0 : Option (Grid 12) := box12112_30_gram1152_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1152_run0_eq : (box12112_30_gram1146_right.bind (run row12112Orientation.signs 6 0x431091639271403143106132)) = box12112_30_gram1152_run0 := by decide +kernel

private theorem box12112_30_gram1152_run : box12112_30_gram1146_right.bind (run row12112Orientation.signs 6 0x431091639271403143106132) = box12112_30_gram1152_run0 :=
  box12112_30_gram1152_run0_eq

private def box12112_30_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1152_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1152_left : Option (Grid 12) := box12112_30_gram1152_leftRows.map Grid.ofRows
private theorem box12112_30_gram1152_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1152_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1152_left := by decide +kernel

private def box12112_30_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1152_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1152_right : Option (Grid 12) := box12112_30_gram1152_rightRows.map Grid.ofRows
private theorem box12112_30_gram1152_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1152_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1152_right := by decide +kernel

private theorem box12112_30_gram1153_run : box12112_30_gram1152_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1152_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1152_left

private def box12112_30_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1152_left 0 0 2 3 (99254695944712) false).map Grid.toRows)
private def box12112_30_gram1153_left : Option (Grid 12) := box12112_30_gram1153_leftRows.map Grid.ofRows
private theorem box12112_30_gram1153_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1152_left 0 0 2 3 (99254695944712) false = box12112_30_gram1153_left := by decide +kernel

private def box12112_30_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1152_left 0 0 2 3 (99254695944712) true).map Grid.toRows)
private def box12112_30_gram1153_right : Option (Grid 12) := box12112_30_gram1153_rightRows.map Grid.ofRows
private theorem box12112_30_gram1153_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1152_left 0 0 2 3 (99254695944712) true = box12112_30_gram1153_right := by decide +kernel

private def box12112_30_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1153_left.bind (run row12112Orientation.signs 11 0x61946430403143214310918393628132603240212130))).map Grid.toRows)
private def box12112_30_gram1154_run0 : Option (Grid 12) := box12112_30_gram1154_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1154_run0_eq : (box12112_30_gram1153_left.bind (run row12112Orientation.signs 11 0x61946430403143214310918393628132603240212130)) = box12112_30_gram1154_run0 := by decide +kernel

private theorem box12112_30_gram1154_run : box12112_30_gram1153_left.bind (run row12112Orientation.signs 11 0x61946430403143214310918393628132603240212130) = box12112_30_gram1154_run0 :=
  box12112_30_gram1154_run0_eq

def box12112_30_gram1154 : Tree 12 := .close 11 0x61946430403143214310918393628132603240212130
private theorem box12112_30_gram1154_checked : box12112_30_gram1154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1153_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1154_run (by decide +kernel)

private def box12112_30_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1153_right.bind (run row12112Orientation.signs 11 0x61949183936281326132643043214310603240212130))).map Grid.toRows)
private def box12112_30_gram1155_run0 : Option (Grid 12) := box12112_30_gram1155_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1155_run0_eq : (box12112_30_gram1153_right.bind (run row12112Orientation.signs 11 0x61949183936281326132643043214310603240212130)) = box12112_30_gram1155_run0 := by decide +kernel

private theorem box12112_30_gram1155_run : box12112_30_gram1153_right.bind (run row12112Orientation.signs 11 0x61949183936281326132643043214310603240212130) = box12112_30_gram1155_run0 :=
  box12112_30_gram1155_run0_eq

def box12112_30_gram1155 : Tree 12 := .close 11 0x61949183936281326132643043214310603240212130
private theorem box12112_30_gram1155_checked : box12112_30_gram1155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1153_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1155_run (by decide +kernel)

def box12112_30_gram1153 : Tree 12 := .split 0 0x0 2 3 (99254695944712) box12112_30_gram1154 box12112_30_gram1155
private theorem box12112_30_gram1153_checked : box12112_30_gram1153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1152_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1153_run box12112_30_gram1153_left_eq box12112_30_gram1153_right_eq box12112_30_gram1154_checked box12112_30_gram1155_checked

private def box12112_30_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1152_right.bind (run row12112Orientation.signs 13 0x6194648384535382863286215321432142859182518286528132))).map Grid.toRows)
private def box12112_30_gram1156_run0 : Option (Grid 12) := box12112_30_gram1156_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1156_run0_eq : (box12112_30_gram1152_right.bind (run row12112Orientation.signs 13 0x6194648384535382863286215321432142859182518286528132)) = box12112_30_gram1156_run0 := by decide +kernel

private theorem box12112_30_gram1156_run : box12112_30_gram1152_right.bind (run row12112Orientation.signs 13 0x6194648384535382863286215321432142859182518286528132) = box12112_30_gram1156_run0 :=
  box12112_30_gram1156_run0_eq

def box12112_30_gram1156 : Tree 12 := .close 13 0x6194648384535382863286215321432142859182518286528132
private theorem box12112_30_gram1156_checked : box12112_30_gram1156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1152_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1156_run (by decide +kernel)

def box12112_30_gram1152 : Tree 12 := .split 6 0x431091639271403143106132 2 8 (-86013174373093) box12112_30_gram1153 box12112_30_gram1156
private theorem box12112_30_gram1152_checked : box12112_30_gram1152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1146_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1152_run box12112_30_gram1152_left_eq box12112_30_gram1152_right_eq box12112_30_gram1153_checked box12112_30_gram1156_checked

def box12112_30_gram1146 : Tree 12 := .split 2 0x40214285 3 6 (33540154705774) box12112_30_gram1147 box12112_30_gram1152
private theorem box12112_30_gram1146_checked : box12112_30_gram1146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1136_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1146_run box12112_30_gram1146_left_eq box12112_30_gram1146_right_eq box12112_30_gram1147_checked box12112_30_gram1152_checked

def box12112_30_gram1136 : Tree 12 := .split 4 0x5132516265326132 2 8 (-97240534856991) box12112_30_gram1137 box12112_30_gram1146
private theorem box12112_30_gram1136_checked : box12112_30_gram1136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1135_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1136_run box12112_30_gram1136_left_eq box12112_30_gram1136_right_eq box12112_30_gram1137_checked box12112_30_gram1146_checked

private def box12112_30_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1135_right.bind (run row12112Orientation.signs 9 0x916393625132927151205062653261326032))).map Grid.toRows)
private def box12112_30_gram1157_run0 : Option (Grid 12) := box12112_30_gram1157_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1157_run0_eq : (box12112_30_gram1135_right.bind (run row12112Orientation.signs 9 0x916393625132927151205062653261326032)) = box12112_30_gram1157_run0 := by decide +kernel

private theorem box12112_30_gram1157_run : box12112_30_gram1135_right.bind (run row12112Orientation.signs 9 0x916393625132927151205062653261326032) = box12112_30_gram1157_run0 :=
  box12112_30_gram1157_run0_eq

private def box12112_30_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1157_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram1157_left : Option (Grid 12) := box12112_30_gram1157_leftRows.map Grid.ofRows
private theorem box12112_30_gram1157_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1157_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram1157_left := by decide +kernel

private def box12112_30_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1157_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram1157_right : Option (Grid 12) := box12112_30_gram1157_rightRows.map Grid.ofRows
private theorem box12112_30_gram1157_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1157_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram1157_right := by decide +kernel

private theorem box12112_30_gram1158_run : box12112_30_gram1157_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1157_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1157_left

private def box12112_30_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1157_left 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram1158_left : Option (Grid 12) := box12112_30_gram1158_leftRows.map Grid.ofRows
private theorem box12112_30_gram1158_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1157_left 0 0 3 6 (57003352704467) false = box12112_30_gram1158_left := by decide +kernel

private def box12112_30_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1157_left 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram1158_right : Option (Grid 12) := box12112_30_gram1158_rightRows.map Grid.ofRows
private theorem box12112_30_gram1158_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1157_left 0 0 3 6 (57003352704467) true = box12112_30_gram1158_right := by decide +kernel

private def box12112_30_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1158_left.bind (run row12112Orientation.signs 8 0x70639362927176838673906286326032))).map Grid.toRows)
private def box12112_30_gram1159_run0 : Option (Grid 12) := box12112_30_gram1159_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1159_run0_eq : (box12112_30_gram1158_left.bind (run row12112Orientation.signs 8 0x70639362927176838673906286326032)) = box12112_30_gram1159_run0 := by decide +kernel

private theorem box12112_30_gram1159_run : box12112_30_gram1158_left.bind (run row12112Orientation.signs 8 0x70639362927176838673906286326032) = box12112_30_gram1159_run0 :=
  box12112_30_gram1159_run0_eq

private def box12112_30_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1159_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1159_left : Option (Grid 12) := box12112_30_gram1159_leftRows.map Grid.ofRows
private theorem box12112_30_gram1159_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1159_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram1159_left := by decide +kernel

private def box12112_30_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1159_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1159_right : Option (Grid 12) := box12112_30_gram1159_rightRows.map Grid.ofRows
private theorem box12112_30_gram1159_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1159_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram1159_right := by decide +kernel

private def box12112_30_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1159_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram1160_run0 : Option (Grid 12) := box12112_30_gram1160_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1160_run0_eq : (box12112_30_gram1159_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram1160_run0 := by decide +kernel

private theorem box12112_30_gram1160_run : box12112_30_gram1159_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram1160_run0 :=
  box12112_30_gram1160_run0_eq

def box12112_30_gram1160 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram1160_checked : box12112_30_gram1160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1159_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1160_run (by decide +kernel)

private def box12112_30_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1159_right.bind (run row12112Orientation.signs 6 0x869090714251918371838132))).map Grid.toRows)
private def box12112_30_gram1161_run0 : Option (Grid 12) := box12112_30_gram1161_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1161_run0_eq : (box12112_30_gram1159_right.bind (run row12112Orientation.signs 6 0x869090714251918371838132)) = box12112_30_gram1161_run0 := by decide +kernel

private theorem box12112_30_gram1161_run : box12112_30_gram1159_right.bind (run row12112Orientation.signs 6 0x869090714251918371838132) = box12112_30_gram1161_run0 :=
  box12112_30_gram1161_run0_eq

private def box12112_30_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1161_run0 0 0 2 3 (99254695944712) false).map Grid.toRows)
private def box12112_30_gram1161_left : Option (Grid 12) := box12112_30_gram1161_leftRows.map Grid.ofRows
private theorem box12112_30_gram1161_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1161_run0 0 0 2 3 (99254695944712) false = box12112_30_gram1161_left := by decide +kernel

private def box12112_30_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1161_run0 0 0 2 3 (99254695944712) true).map Grid.toRows)
private def box12112_30_gram1161_right : Option (Grid 12) := box12112_30_gram1161_rightRows.map Grid.ofRows
private theorem box12112_30_gram1161_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1161_run0 0 0 2 3 (99254695944712) true = box12112_30_gram1161_right := by decide +kernel

private def box12112_30_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1161_left.bind (run row12112Orientation.signs 8 0x61946430403143214310613240212130))).map Grid.toRows)
private def box12112_30_gram1162_run0 : Option (Grid 12) := box12112_30_gram1162_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1162_run0_eq : (box12112_30_gram1161_left.bind (run row12112Orientation.signs 8 0x61946430403143214310613240212130)) = box12112_30_gram1162_run0 := by decide +kernel

private theorem box12112_30_gram1162_run : box12112_30_gram1161_left.bind (run row12112Orientation.signs 8 0x61946430403143214310613240212130) = box12112_30_gram1162_run0 :=
  box12112_30_gram1162_run0_eq

def box12112_30_gram1162 : Tree 12 := .close 8 0x61946430403143214310613240212130
private theorem box12112_30_gram1162_checked : box12112_30_gram1162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1161_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1162_run (by decide +kernel)

private def box12112_30_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1161_right.bind (run row12112Orientation.signs 22 0x9461643043109183406393628132613260329271403143212130431042103210928672834253863240212130))).map Grid.toRows)
private def box12112_30_gram1163_run0 : Option (Grid 12) := box12112_30_gram1163_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1163_run0_eq : (box12112_30_gram1161_right.bind (run row12112Orientation.signs 22 0x9461643043109183406393628132613260329271403143212130431042103210928672834253863240212130)) = box12112_30_gram1163_run0 := by decide +kernel

private theorem box12112_30_gram1163_run : box12112_30_gram1161_right.bind (run row12112Orientation.signs 22 0x9461643043109183406393628132613260329271403143212130431042103210928672834253863240212130) = box12112_30_gram1163_run0 :=
  box12112_30_gram1163_run0_eq

def box12112_30_gram1163 : Tree 12 := .close 22 0x9461643043109183406393628132613260329271403143212130431042103210928672834253863240212130
private theorem box12112_30_gram1163_checked : box12112_30_gram1163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1161_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1163_run (by decide +kernel)

def box12112_30_gram1161 : Tree 12 := .split 6 0x869090714251918371838132 2 3 (99254695944712) box12112_30_gram1162 box12112_30_gram1163
private theorem box12112_30_gram1161_checked : box12112_30_gram1161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1159_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1161_run box12112_30_gram1161_left_eq box12112_30_gram1161_right_eq box12112_30_gram1162_checked box12112_30_gram1163_checked

def box12112_30_gram1159 : Tree 12 := .split 8 0x70639362927176838673906286326032 2 8 (-108467895340889) box12112_30_gram1160 box12112_30_gram1161
private theorem box12112_30_gram1159_checked : box12112_30_gram1159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1158_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1159_run box12112_30_gram1159_left_eq box12112_30_gram1159_right_eq box12112_30_gram1160_checked box12112_30_gram1161_checked

private theorem box12112_30_gram1164_run : box12112_30_gram1158_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1158_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1158_right

private def box12112_30_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1158_right 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram1164_left : Option (Grid 12) := box12112_30_gram1164_leftRows.map Grid.ofRows
private theorem box12112_30_gram1164_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1158_right 0 0 2 8 (-108467895340889) false = box12112_30_gram1164_left := by decide +kernel

private def box12112_30_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1158_right 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram1164_right : Option (Grid 12) := box12112_30_gram1164_rightRows.map Grid.ofRows
private theorem box12112_30_gram1164_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1158_right 0 0 2 8 (-108467895340889) true = box12112_30_gram1164_right := by decide +kernel

private def box12112_30_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1164_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram1165_run0 : Option (Grid 12) := box12112_30_gram1165_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1165_run0_eq : (box12112_30_gram1164_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram1165_run0 := by decide +kernel

private theorem box12112_30_gram1165_run : box12112_30_gram1164_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram1165_run0 :=
  box12112_30_gram1165_run0_eq

def box12112_30_gram1165 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram1165_checked : box12112_30_gram1165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1164_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1165_run (by decide +kernel)

private def box12112_30_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1164_right.bind (run row12112Orientation.signs 1 0x4251))).map Grid.toRows)
private def box12112_30_gram1166_run0 : Option (Grid 12) := box12112_30_gram1166_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1166_run0_eq : (box12112_30_gram1164_right.bind (run row12112Orientation.signs 1 0x4251)) = box12112_30_gram1166_run0 := by decide +kernel

private theorem box12112_30_gram1166_run : box12112_30_gram1164_right.bind (run row12112Orientation.signs 1 0x4251) = box12112_30_gram1166_run0 :=
  box12112_30_gram1166_run0_eq

private def box12112_30_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1166_run0 0 0 2 3 (99254695944712) false).map Grid.toRows)
private def box12112_30_gram1166_left : Option (Grid 12) := box12112_30_gram1166_leftRows.map Grid.ofRows
private theorem box12112_30_gram1166_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1166_run0 0 0 2 3 (99254695944712) false = box12112_30_gram1166_left := by decide +kernel

private def box12112_30_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1166_run0 0 0 2 3 (99254695944712) true).map Grid.toRows)
private def box12112_30_gram1166_right : Option (Grid 12) := box12112_30_gram1166_rightRows.map Grid.ofRows
private theorem box12112_30_gram1166_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1166_run0 0 0 2 3 (99254695944712) true = box12112_30_gram1166_right := by decide +kernel

private def box12112_30_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1166_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091626132603240212130))).map Grid.toRows)
private def box12112_30_gram1167_run0 : Option (Grid 12) := box12112_30_gram1167_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1167_run0_eq : (box12112_30_gram1166_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091626132603240212130)) = box12112_30_gram1167_run0 := by decide +kernel

private theorem box12112_30_gram1167_run : box12112_30_gram1166_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091626132603240212130) = box12112_30_gram1167_run0 :=
  box12112_30_gram1167_run0_eq

def box12112_30_gram1167 : Tree 12 := .close 10 0x6194643040314321431091626132603240212130
private theorem box12112_30_gram1167_checked : box12112_30_gram1167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1166_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1167_run (by decide +kernel)

private def box12112_30_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1166_right.bind (run row12112Orientation.signs 11 0x61949183813261326430603240314321431040212130))).map Grid.toRows)
private def box12112_30_gram1168_run0 : Option (Grid 12) := box12112_30_gram1168_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1168_run0_eq : (box12112_30_gram1166_right.bind (run row12112Orientation.signs 11 0x61949183813261326430603240314321431040212130)) = box12112_30_gram1168_run0 := by decide +kernel

private theorem box12112_30_gram1168_run : box12112_30_gram1166_right.bind (run row12112Orientation.signs 11 0x61949183813261326430603240314321431040212130) = box12112_30_gram1168_run0 :=
  box12112_30_gram1168_run0_eq

def box12112_30_gram1168 : Tree 12 := .close 11 0x61949183813261326430603240314321431040212130
private theorem box12112_30_gram1168_checked : box12112_30_gram1168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1166_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1168_run (by decide +kernel)

def box12112_30_gram1166 : Tree 12 := .split 1 0x4251 2 3 (99254695944712) box12112_30_gram1167 box12112_30_gram1168
private theorem box12112_30_gram1166_checked : box12112_30_gram1166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1164_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1166_run box12112_30_gram1166_left_eq box12112_30_gram1166_right_eq box12112_30_gram1167_checked box12112_30_gram1168_checked

def box12112_30_gram1164 : Tree 12 := .split 0 0x0 2 8 (-108467895340889) box12112_30_gram1165 box12112_30_gram1166
private theorem box12112_30_gram1164_checked : box12112_30_gram1164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1158_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1164_run box12112_30_gram1164_left_eq box12112_30_gram1164_right_eq box12112_30_gram1165_checked box12112_30_gram1166_checked

def box12112_30_gram1158 : Tree 12 := .split 0 0x0 3 6 (57003352704467) box12112_30_gram1159 box12112_30_gram1164
private theorem box12112_30_gram1158_checked : box12112_30_gram1158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1157_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1158_run box12112_30_gram1158_left_eq box12112_30_gram1158_right_eq box12112_30_gram1159_checked box12112_30_gram1164_checked

private def box12112_30_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1157_right.bind (run row12112Orientation.signs 2 0x40214285))).map Grid.toRows)
private def box12112_30_gram1169_run0 : Option (Grid 12) := box12112_30_gram1169_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1169_run0_eq : (box12112_30_gram1157_right.bind (run row12112Orientation.signs 2 0x40214285)) = box12112_30_gram1169_run0 := by decide +kernel

private theorem box12112_30_gram1169_run : box12112_30_gram1157_right.bind (run row12112Orientation.signs 2 0x40214285) = box12112_30_gram1169_run0 :=
  box12112_30_gram1169_run0_eq

private def box12112_30_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1169_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram1169_left : Option (Grid 12) := box12112_30_gram1169_leftRows.map Grid.ofRows
private theorem box12112_30_gram1169_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1169_run0 0 0 3 6 (57003352704467) false = box12112_30_gram1169_left := by decide +kernel

private def box12112_30_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1169_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram1169_right : Option (Grid 12) := box12112_30_gram1169_rightRows.map Grid.ofRows
private theorem box12112_30_gram1169_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1169_run0 0 0 3 6 (57003352704467) true = box12112_30_gram1169_right := by decide +kernel

private def box12112_30_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1169_left.bind (run row12112Orientation.signs 5 0x43109163613240314310))).map Grid.toRows)
private def box12112_30_gram1170_run0 : Option (Grid 12) := box12112_30_gram1170_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1170_run0_eq : (box12112_30_gram1169_left.bind (run row12112Orientation.signs 5 0x43109163613240314310)) = box12112_30_gram1170_run0 := by decide +kernel

private theorem box12112_30_gram1170_run : box12112_30_gram1169_left.bind (run row12112Orientation.signs 5 0x43109163613240314310) = box12112_30_gram1170_run0 :=
  box12112_30_gram1170_run0_eq

private def box12112_30_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1170_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1170_left : Option (Grid 12) := box12112_30_gram1170_leftRows.map Grid.ofRows
private theorem box12112_30_gram1170_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1170_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1170_left := by decide +kernel

private def box12112_30_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1170_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1170_right : Option (Grid 12) := box12112_30_gram1170_rightRows.map Grid.ofRows
private theorem box12112_30_gram1170_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1170_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1170_right := by decide +kernel

private theorem box12112_30_gram1171_run : box12112_30_gram1170_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1170_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1170_left

private def box12112_30_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1170_left 0 0 2 3 (99254695944712) false).map Grid.toRows)
private def box12112_30_gram1171_left : Option (Grid 12) := box12112_30_gram1171_leftRows.map Grid.ofRows
private theorem box12112_30_gram1171_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1170_left 0 0 2 3 (99254695944712) false = box12112_30_gram1171_left := by decide +kernel

private def box12112_30_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1170_left 0 0 2 3 (99254695944712) true).map Grid.toRows)
private def box12112_30_gram1171_right : Option (Grid 12) := box12112_30_gram1171_rightRows.map Grid.ofRows
private theorem box12112_30_gram1171_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1170_left 0 0 2 3 (99254695944712) true = box12112_30_gram1171_right := by decide +kernel

private def box12112_30_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1171_left.bind (run row12112Orientation.signs 9 0x619464304031432143109162613240212130))).map Grid.toRows)
private def box12112_30_gram1172_run0 : Option (Grid 12) := box12112_30_gram1172_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1172_run0_eq : (box12112_30_gram1171_left.bind (run row12112Orientation.signs 9 0x619464304031432143109162613240212130)) = box12112_30_gram1172_run0 := by decide +kernel

private theorem box12112_30_gram1172_run : box12112_30_gram1171_left.bind (run row12112Orientation.signs 9 0x619464304031432143109162613240212130) = box12112_30_gram1172_run0 :=
  box12112_30_gram1172_run0_eq

def box12112_30_gram1172 : Tree 12 := .close 9 0x619464304031432143109162613240212130
private theorem box12112_30_gram1172_checked : box12112_30_gram1172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1171_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1172_run (by decide +kernel)

private def box12112_30_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1171_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130))).map Grid.toRows)
private def box12112_30_gram1173_run0 : Option (Grid 12) := box12112_30_gram1173_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1173_run0_eq : (box12112_30_gram1171_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130)) = box12112_30_gram1173_run0 := by decide +kernel

private theorem box12112_30_gram1173_run : box12112_30_gram1171_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130) = box12112_30_gram1173_run0 :=
  box12112_30_gram1173_run0_eq

def box12112_30_gram1173 : Tree 12 := .close 9 0x619491626132643040314321431040212130
private theorem box12112_30_gram1173_checked : box12112_30_gram1173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1171_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1173_run (by decide +kernel)

def box12112_30_gram1171 : Tree 12 := .split 0 0x0 2 3 (99254695944712) box12112_30_gram1172 box12112_30_gram1173
private theorem box12112_30_gram1171_checked : box12112_30_gram1171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1170_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1171_run box12112_30_gram1171_left_eq box12112_30_gram1171_right_eq box12112_30_gram1172_checked box12112_30_gram1173_checked

private def box12112_30_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1170_right.bind (run row12112Orientation.signs 11 0x61949162648192718431862143214285718386528132))).map Grid.toRows)
private def box12112_30_gram1174_run0 : Option (Grid 12) := box12112_30_gram1174_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1174_run0_eq : (box12112_30_gram1170_right.bind (run row12112Orientation.signs 11 0x61949162648192718431862143214285718386528132)) = box12112_30_gram1174_run0 := by decide +kernel

private theorem box12112_30_gram1174_run : box12112_30_gram1170_right.bind (run row12112Orientation.signs 11 0x61949162648192718431862143214285718386528132) = box12112_30_gram1174_run0 :=
  box12112_30_gram1174_run0_eq

def box12112_30_gram1174 : Tree 12 := .close 11 0x61949162648192718431862143214285718386528132
private theorem box12112_30_gram1174_checked : box12112_30_gram1174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1170_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1174_run (by decide +kernel)

def box12112_30_gram1170 : Tree 12 := .split 5 0x43109163613240314310 2 8 (-86013174373093) box12112_30_gram1171 box12112_30_gram1174
private theorem box12112_30_gram1170_checked : box12112_30_gram1170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1169_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1170_run box12112_30_gram1170_left_eq box12112_30_gram1170_right_eq box12112_30_gram1171_checked box12112_30_gram1174_checked

private def box12112_30_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1169_right.bind (run row12112Orientation.signs 8 0x43104210726370634031431076838163))).map Grid.toRows)
private def box12112_30_gram1175_run0 : Option (Grid 12) := box12112_30_gram1175_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1175_run0_eq : (box12112_30_gram1169_right.bind (run row12112Orientation.signs 8 0x43104210726370634031431076838163)) = box12112_30_gram1175_run0 := by decide +kernel

private theorem box12112_30_gram1175_run : box12112_30_gram1169_right.bind (run row12112Orientation.signs 8 0x43104210726370634031431076838163) = box12112_30_gram1175_run0 :=
  box12112_30_gram1175_run0_eq

private def box12112_30_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1175_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram1175_left : Option (Grid 12) := box12112_30_gram1175_leftRows.map Grid.ofRows
private theorem box12112_30_gram1175_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1175_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram1175_left := by decide +kernel

private def box12112_30_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1175_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram1175_right : Option (Grid 12) := box12112_30_gram1175_rightRows.map Grid.ofRows
private theorem box12112_30_gram1175_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1175_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram1175_right := by decide +kernel

private theorem box12112_30_gram1176_run : box12112_30_gram1175_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1175_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1175_left

private def box12112_30_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1175_left 0 0 2 3 (99254695944712) false).map Grid.toRows)
private def box12112_30_gram1176_left : Option (Grid 12) := box12112_30_gram1176_leftRows.map Grid.ofRows
private theorem box12112_30_gram1176_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1175_left 0 0 2 3 (99254695944712) false = box12112_30_gram1176_left := by decide +kernel

private def box12112_30_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1175_left 0 0 2 3 (99254695944712) true).map Grid.toRows)
private def box12112_30_gram1176_right : Option (Grid 12) := box12112_30_gram1176_rightRows.map Grid.ofRows
private theorem box12112_30_gram1176_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1175_left 0 0 2 3 (99254695944712) true = box12112_30_gram1176_right := by decide +kernel

private def box12112_30_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1176_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143109162613240212130))).map Grid.toRows)
private def box12112_30_gram1177_run0 : Option (Grid 12) := box12112_30_gram1177_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1177_run0_eq : (box12112_30_gram1176_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143109162613240212130)) = box12112_30_gram1177_run0 := by decide +kernel

private theorem box12112_30_gram1177_run : box12112_30_gram1176_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143109162613240212130) = box12112_30_gram1177_run0 :=
  box12112_30_gram1177_run0_eq

def box12112_30_gram1177 : Tree 12 := .close 10 0x6194643040634031432143109162613240212130
private theorem box12112_30_gram1177_checked : box12112_30_gram1177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1176_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1177_run (by decide +kernel)

private def box12112_30_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1176_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130))).map Grid.toRows)
private def box12112_30_gram1178_run0 : Option (Grid 12) := box12112_30_gram1178_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1178_run0_eq : (box12112_30_gram1176_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130)) = box12112_30_gram1178_run0 := by decide +kernel

private theorem box12112_30_gram1178_run : box12112_30_gram1176_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130) = box12112_30_gram1178_run0 :=
  box12112_30_gram1178_run0_eq

def box12112_30_gram1178 : Tree 12 := .close 9 0x619491626132643040314321431040212130
private theorem box12112_30_gram1178_checked : box12112_30_gram1178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1176_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1178_run (by decide +kernel)

def box12112_30_gram1176 : Tree 12 := .split 0 0x0 2 3 (99254695944712) box12112_30_gram1177 box12112_30_gram1178
private theorem box12112_30_gram1176_checked : box12112_30_gram1176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1175_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1176_run box12112_30_gram1176_left_eq box12112_30_gram1176_right_eq box12112_30_gram1177_checked box12112_30_gram1178_checked

private def box12112_30_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1175_right.bind (run row12112Orientation.signs 13 0x2143436264324281847174214321742042857283718381327280))).map Grid.toRows)
private def box12112_30_gram1179_run0 : Option (Grid 12) := box12112_30_gram1179_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1179_run0_eq : (box12112_30_gram1175_right.bind (run row12112Orientation.signs 13 0x2143436264324281847174214321742042857283718381327280)) = box12112_30_gram1179_run0 := by decide +kernel

private theorem box12112_30_gram1179_run : box12112_30_gram1175_right.bind (run row12112Orientation.signs 13 0x2143436264324281847174214321742042857283718381327280) = box12112_30_gram1179_run0 :=
  box12112_30_gram1179_run0_eq

def box12112_30_gram1179 : Tree 12 := .close 13 0x2143436264324281847174214321742042857283718381327280
private theorem box12112_30_gram1179_checked : box12112_30_gram1179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1175_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1179_run (by decide +kernel)

def box12112_30_gram1175 : Tree 12 := .split 8 0x43104210726370634031431076838163 2 8 (-86013174373093) box12112_30_gram1176 box12112_30_gram1179
private theorem box12112_30_gram1175_checked : box12112_30_gram1175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1169_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1175_run box12112_30_gram1175_left_eq box12112_30_gram1175_right_eq box12112_30_gram1176_checked box12112_30_gram1179_checked

def box12112_30_gram1169 : Tree 12 := .split 2 0x40214285 3 6 (57003352704467) box12112_30_gram1170 box12112_30_gram1175
private theorem box12112_30_gram1169_checked : box12112_30_gram1169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1157_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1169_run box12112_30_gram1169_left_eq box12112_30_gram1169_right_eq box12112_30_gram1170_checked box12112_30_gram1175_checked

def box12112_30_gram1157 : Tree 12 := .split 9 0x916393625132927151205062653261326032 2 8 (-97240534856991) box12112_30_gram1158 box12112_30_gram1169
private theorem box12112_30_gram1157_checked : box12112_30_gram1157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1135_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1157_run box12112_30_gram1157_left_eq box12112_30_gram1157_right_eq box12112_30_gram1158_checked box12112_30_gram1169_checked

def box12112_30_gram1135 : Tree 12 := .split 1 0x7283 3 6 (45271753705121) box12112_30_gram1136 box12112_30_gram1157
private theorem box12112_30_gram1135_checked : box12112_30_gram1135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1134_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1135_run box12112_30_gram1135_left_eq box12112_30_gram1135_right_eq box12112_30_gram1136_checked box12112_30_gram1157_checked

private def box12112_30_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1134_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_30_gram1180_run0 : Option (Grid 12) := box12112_30_gram1180_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1180_run0_eq : (box12112_30_gram1134_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_30_gram1180_run0 := by decide +kernel

private theorem box12112_30_gram1180_run : box12112_30_gram1134_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_30_gram1180_run0 :=
  box12112_30_gram1180_run0_eq

def box12112_30_gram1180 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_30_gram1180_checked : box12112_30_gram1180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1134_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1180_run (by decide +kernel)

def box12112_30_gram1134 : Tree 12 := .split 0 0x0 2 8 (-74785813889195) box12112_30_gram1135 box12112_30_gram1180
private theorem box12112_30_gram1134_checked : box12112_30_gram1134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1133_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1134_run box12112_30_gram1134_left_eq box12112_30_gram1134_right_eq box12112_30_gram1135_checked box12112_30_gram1180_checked

private def box12112_30_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1133_right.bind (run row12112Orientation.signs 3 0x768386736132))).map Grid.toRows)
private def box12112_30_gram1181_run0 : Option (Grid 12) := box12112_30_gram1181_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1181_run0_eq : (box12112_30_gram1133_right.bind (run row12112Orientation.signs 3 0x768386736132)) = box12112_30_gram1181_run0 := by decide +kernel

private theorem box12112_30_gram1181_run : box12112_30_gram1133_right.bind (run row12112Orientation.signs 3 0x768386736132) = box12112_30_gram1181_run0 :=
  box12112_30_gram1181_run0_eq

private def box12112_30_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1181_run0 0 0 2 8 (-74785813889195) false).map Grid.toRows)
private def box12112_30_gram1181_left : Option (Grid 12) := box12112_30_gram1181_leftRows.map Grid.ofRows
private theorem box12112_30_gram1181_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1181_run0 0 0 2 8 (-74785813889195) false = box12112_30_gram1181_left := by decide +kernel

private def box12112_30_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1181_run0 0 0 2 8 (-74785813889195) true).map Grid.toRows)
private def box12112_30_gram1181_right : Option (Grid 12) := box12112_30_gram1181_rightRows.map Grid.ofRows
private theorem box12112_30_gram1181_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1181_run0 0 0 2 8 (-74785813889195) true = box12112_30_gram1181_right := by decide +kernel

private def box12112_30_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1181_left.bind (run row12112Orientation.signs 3 0x927172836582))).map Grid.toRows)
private def box12112_30_gram1182_run0 : Option (Grid 12) := box12112_30_gram1182_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1182_run0_eq : (box12112_30_gram1181_left.bind (run row12112Orientation.signs 3 0x927172836582)) = box12112_30_gram1182_run0 := by decide +kernel

private theorem box12112_30_gram1182_run : box12112_30_gram1181_left.bind (run row12112Orientation.signs 3 0x927172836582) = box12112_30_gram1182_run0 :=
  box12112_30_gram1182_run0_eq

private def box12112_30_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1182_run0 0 0 3 6 (92198149702507) false).map Grid.toRows)
private def box12112_30_gram1182_left : Option (Grid 12) := box12112_30_gram1182_leftRows.map Grid.ofRows
private theorem box12112_30_gram1182_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1182_run0 0 0 3 6 (92198149702507) false = box12112_30_gram1182_left := by decide +kernel

private def box12112_30_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1182_run0 0 0 3 6 (92198149702507) true).map Grid.toRows)
private def box12112_30_gram1182_right : Option (Grid 12) := box12112_30_gram1182_rightRows.map Grid.ofRows
private theorem box12112_30_gram1182_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1182_run0 0 0 3 6 (92198149702507) true = box12112_30_gram1182_right := by decide +kernel

private def box12112_30_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1182_left.bind (run row12112Orientation.signs 20 0x4210403143919362916292714251726391625132b120512076839163b06350639362653261326032))).map Grid.toRows)
private def box12112_30_gram1183_run0 : Option (Grid 12) := box12112_30_gram1183_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1183_run0_eq : (box12112_30_gram1182_left.bind (run row12112Orientation.signs 20 0x4210403143919362916292714251726391625132b120512076839163b06350639362653261326032)) = box12112_30_gram1183_run0 := by decide +kernel

private theorem box12112_30_gram1183_run : box12112_30_gram1182_left.bind (run row12112Orientation.signs 20 0x4210403143919362916292714251726391625132b120512076839163b06350639362653261326032) = box12112_30_gram1183_run0 :=
  box12112_30_gram1183_run0_eq

private def box12112_30_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1183_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram1183_left : Option (Grid 12) := box12112_30_gram1183_leftRows.map Grid.ofRows
private theorem box12112_30_gram1183_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1183_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram1183_left := by decide +kernel

private def box12112_30_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1183_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram1183_right : Option (Grid 12) := box12112_30_gram1183_rightRows.map Grid.ofRows
private theorem box12112_30_gram1183_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1183_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram1183_right := by decide +kernel

private def box12112_30_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1183_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_30_gram1184_run0 : Option (Grid 12) := box12112_30_gram1184_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1184_run0_eq : (box12112_30_gram1183_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_30_gram1184_run0 := by decide +kernel

private theorem box12112_30_gram1184_run : box12112_30_gram1183_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_30_gram1184_run0 :=
  box12112_30_gram1184_run0_eq

private def box12112_30_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1184_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram1184_left : Option (Grid 12) := box12112_30_gram1184_leftRows.map Grid.ofRows
private theorem box12112_30_gram1184_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1184_run0 0 0 3 6 (80466550703160) false = box12112_30_gram1184_left := by decide +kernel

private def box12112_30_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1184_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram1184_right : Option (Grid 12) := box12112_30_gram1184_rightRows.map Grid.ofRows
private theorem box12112_30_gram1184_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1184_run0 0 0 3 6 (80466550703160) true = box12112_30_gram1184_right := by decide +kernel

private def box12112_30_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1184_left.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261403143216430423061944263b1724031432164304230b2634031432143919362916261326032))).map Grid.toRows)
private def box12112_30_gram1185_run0 : Option (Grid 12) := box12112_30_gram1185_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1185_run0_eq : (box12112_30_gram1184_left.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261403143216430423061944263b1724031432164304230b2634031432143919362916261326032)) = box12112_30_gram1185_run0 := by decide +kernel

private def box12112_30_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1185_run0.bind (run row12112Orientation.signs 9 0xb172b142b432b26142614230b387b1a4a194))).map Grid.toRows)
private def box12112_30_gram1185_run32 : Option (Grid 12) := box12112_30_gram1185_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1185_run32_eq : (box12112_30_gram1185_run0.bind (run row12112Orientation.signs 9 0xb172b142b432b26142614230b387b1a4a194)) = box12112_30_gram1185_run32 := by decide +kernel

private theorem box12112_30_gram1185_run : box12112_30_gram1184_left.bind (run row12112Orientation.signs 41 0xb172b142b432b26142614230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261403143216430423061944263b1724031432164304230b2634031432143919362916261326032) = box12112_30_gram1185_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb172b142b432b26142614230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261403143216430423061944263b1724031432164304230b2634031432143919362916261326032 box12112_30_gram1185_run0_eq (box12112_30_gram1185_run32_eq)

def box12112_30_gram1185 : Tree 12 := .close 41 0xb172b142b432b26142614230b387b1a4a1946194a9649164b873b463b172b342a142a632b4326432b2614261403143216430423061944263b1724031432164304230b2634031432143919362916261326032
private theorem box12112_30_gram1185_checked : box12112_30_gram1185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1184_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1185_run (by decide +kernel)

private def box12112_30_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1184_right.bind (run row12112Orientation.signs 32 0x61b7619476b371b2b172b342b142b432b26142617621432164304230b387b1a4a19461949164b873b342a142b4324031432164304230b26342634063b1724031432164304230b387b86340314321b387b863b2634391916261326032))).map Grid.toRows)
private def box12112_30_gram1186_run0 : Option (Grid 12) := box12112_30_gram1186_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1186_run0_eq : (box12112_30_gram1184_right.bind (run row12112Orientation.signs 32 0x61b7619476b371b2b172b342b142b432b26142617621432164304230b387b1a4a19461949164b873b342a142b4324031432164304230b26342634063b1724031432164304230b387b86340314321b387b863b2634391916261326032)) = box12112_30_gram1186_run0 := by decide +kernel

private def box12112_30_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1186_run0.bind (run row12112Orientation.signs 14 0x61b7619476b371b2b172b342b142b432b26142617621432164304230))).map Grid.toRows)
private def box12112_30_gram1186_run32 : Option (Grid 12) := box12112_30_gram1186_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1186_run32_eq : (box12112_30_gram1186_run0.bind (run row12112Orientation.signs 14 0x61b7619476b371b2b172b342b142b432b26142617621432164304230)) = box12112_30_gram1186_run32 := by decide +kernel

private theorem box12112_30_gram1186_run : box12112_30_gram1184_right.bind (run row12112Orientation.signs 46 0x61b7619476b371b2b172b342b142b432b26142617621432164304230b387b1a4a19461949164b873b342a142b4324031432164304230b26342634063b1724031432164304230b387b86340314321b387b863b2634391916261326032) = box12112_30_gram1186_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x61b7619476b371b2b172b342b142b432b26142617621432164304230b387b1a4a19461949164b873b342a142b4324031432164304230b26342634063b1724031432164304230b387b86340314321b387b863b2634391916261326032 box12112_30_gram1186_run0_eq (box12112_30_gram1186_run32_eq)

def box12112_30_gram1186 : Tree 12 := .close 46 0x61b7619476b371b2b172b342b142b432b26142617621432164304230b387b1a4a19461949164b873b342a142b4324031432164304230b26342634063b1724031432164304230b387b86340314321b387b863b2634391916261326032
private theorem box12112_30_gram1186_checked : box12112_30_gram1186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1184_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1186_run (by decide +kernel)

def box12112_30_gram1184 : Tree 12 := .split 1 0x7283 3 6 (80466550703160) box12112_30_gram1185 box12112_30_gram1186
private theorem box12112_30_gram1184_checked : box12112_30_gram1184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1183_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1184_run box12112_30_gram1184_left_eq box12112_30_gram1184_right_eq box12112_30_gram1185_checked box12112_30_gram1186_checked

private def box12112_30_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1183_right.bind (run row12112Orientation.signs 2 0x40214285))).map Grid.toRows)
private def box12112_30_gram1187_run0 : Option (Grid 12) := box12112_30_gram1187_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1187_run0_eq : (box12112_30_gram1183_right.bind (run row12112Orientation.signs 2 0x40214285)) = box12112_30_gram1187_run0 := by decide +kernel

private theorem box12112_30_gram1187_run : box12112_30_gram1183_right.bind (run row12112Orientation.signs 2 0x40214285) = box12112_30_gram1187_run0 :=
  box12112_30_gram1187_run0_eq

private def box12112_30_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1187_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram1187_left : Option (Grid 12) := box12112_30_gram1187_leftRows.map Grid.ofRows
private theorem box12112_30_gram1187_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1187_run0 0 0 3 6 (80466550703160) false = box12112_30_gram1187_left := by decide +kernel

private def box12112_30_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1187_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram1187_right : Option (Grid 12) := box12112_30_gram1187_rightRows.map Grid.ofRows
private theorem box12112_30_gram1187_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1187_run0 0 0 3 6 (80466550703160) true = box12112_30_gram1187_right := by decide +kernel

private def box12112_30_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1187_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b1a46194b342a142b4326432b26142614031432164304230b3876194a15442635482b17240314321b86064304230b263b0634063403143217280b387726370634391b8607683b063916261326032))).map Grid.toRows)
private def box12112_30_gram1188_run0 : Option (Grid 12) := box12112_30_gram1188_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1188_run0_eq : (box12112_30_gram1187_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261326143214230b1a46194b342a142b4326432b26142614031432164304230b3876194a15442635482b17240314321b86064304230b263b0634063403143217280b387726370634391b8607683b063916261326032)) = box12112_30_gram1188_run0 := by decide +kernel

private def box12112_30_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1188_run0.bind (run row12112Orientation.signs 15 0xb172b142b432b2614261326143214230b1a46194b342a142b4326432b261))).map Grid.toRows)
private def box12112_30_gram1188_run32 : Option (Grid 12) := box12112_30_gram1188_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1188_run32_eq : (box12112_30_gram1188_run0.bind (run row12112Orientation.signs 15 0xb172b142b432b2614261326143214230b1a46194b342a142b4326432b261)) = box12112_30_gram1188_run32 := by decide +kernel

private theorem box12112_30_gram1188_run : box12112_30_gram1187_left.bind (run row12112Orientation.signs 47 0xb172b142b432b2614261326143214230b1a46194b342a142b4326432b26142614031432164304230b3876194a15442635482b17240314321b86064304230b263b0634063403143217280b387726370634391b8607683b063916261326032) = box12112_30_gram1188_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb172b142b432b2614261326143214230b1a46194b342a142b4326432b26142614031432164304230b3876194a15442635482b17240314321b86064304230b263b0634063403143217280b387726370634391b8607683b063916261326032 box12112_30_gram1188_run0_eq (box12112_30_gram1188_run32_eq)

def box12112_30_gram1188 : Tree 12 := .close 47 0xb172b142b432b2614261326143214230b1a46194b342a142b4326432b26142614031432164304230b3876194a15442635482b17240314321b86064304230b263b0634063403143217280b387726370634391b8607683b063916261326032
private theorem box12112_30_gram1188_checked : box12112_30_gram1188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1187_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1188_run (by decide +kernel)

private def box12112_30_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1187_right.bind (run row12112Orientation.signs 32 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432926140314321643042306194b263426340634031432164304230b387b863403143217280b387b8637263706343919271b3877683b863726393626032))).map Grid.toRows)
private def box12112_30_gram1189_run0 : Option (Grid 12) := box12112_30_gram1189_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1189_run0_eq : (box12112_30_gram1187_right.bind (run row12112Orientation.signs 32 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432926140314321643042306194b263426340634031432164304230b387b863403143217280b387b8637263706343919271b3877683b863726393626032)) = box12112_30_gram1189_run0 := by decide +kernel

private def box12112_30_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1189_run0.bind (run row12112Orientation.signs 32 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342))).map Grid.toRows)
private def box12112_30_gram1189_run32 : Option (Grid 12) := box12112_30_gram1189_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1189_run32_eq : (box12112_30_gram1189_run0.bind (run row12112Orientation.signs 32 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342)) = box12112_30_gram1189_run32 := by decide +kernel

private def box12112_30_gram1189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1189_run32.bind (run row12112Orientation.signs 2 0xb07670b4))).map Grid.toRows)
private def box12112_30_gram1189_run64 : Option (Grid 12) := box12112_30_gram1189_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1189_run64_eq : (box12112_30_gram1189_run32.bind (run row12112Orientation.signs 2 0xb07670b4)) = box12112_30_gram1189_run64 := by decide +kernel

private theorem box12112_30_gram1189_run : box12112_30_gram1187_right.bind (run row12112Orientation.signs 66 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432926140314321643042306194b263426340634031432164304230b387b863403143217280b387b8637263706343919271b3877683b863726393626032) = box12112_30_gram1189_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432926140314321643042306194b263426340634031432164304230b387b863403143217280b387b8637263706343919271b3877683b863726393626032 box12112_30_gram1189_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342 box12112_30_gram1189_run32_eq (box12112_30_gram1189_run64_eq))

def box12112_30_gram1189 : Tree 12 := .close 66 0xb07670b4b074b463b06370634063764374b2b372b342b432b2614261403176217421432164304230b387b1a4a19461949164a9547483b8734263406395825482b172b342a142b432926140314321643042306194b263426340634031432164304230b387b863403143217280b387b8637263706343919271b3877683b863726393626032
private theorem box12112_30_gram1189_checked : box12112_30_gram1189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1187_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1189_run (by decide +kernel)

def box12112_30_gram1187 : Tree 12 := .split 2 0x40214285 3 6 (80466550703160) box12112_30_gram1188 box12112_30_gram1189
private theorem box12112_30_gram1187_checked : box12112_30_gram1187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1183_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1187_run box12112_30_gram1187_left_eq box12112_30_gram1187_right_eq box12112_30_gram1188_checked box12112_30_gram1189_checked

def box12112_30_gram1183 : Tree 12 := .split 20 0x4210403143919362916292714251726391625132b120512076839163b06350639362653261326032 2 8 (-97240534856991) box12112_30_gram1184 box12112_30_gram1187
private theorem box12112_30_gram1183_checked : box12112_30_gram1183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1182_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1183_run box12112_30_gram1183_left_eq box12112_30_gram1183_right_eq box12112_30_gram1184_checked box12112_30_gram1187_checked

private def box12112_30_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1182_right.bind (run row12112Orientation.signs 32 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b2636432403143214230b387403143214210439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032))).map Grid.toRows)
private def box12112_30_gram1190_run0 : Option (Grid 12) := box12112_30_gram1190_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1190_run0_eq : (box12112_30_gram1182_right.bind (run row12112Orientation.signs 32 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b2636432403143214230b387403143214210439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032)) = box12112_30_gram1190_run0 := by decide +kernel

private def box12112_30_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1190_run0.bind (run row12112Orientation.signs 32 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b263))).map Grid.toRows)
private def box12112_30_gram1190_run32 : Option (Grid 12) := box12112_30_gram1190_run32Rows.map Grid.ofRows
private theorem box12112_30_gram1190_run32_eq : (box12112_30_gram1190_run0.bind (run row12112Orientation.signs 32 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b263)) = box12112_30_gram1190_run32 := by decide +kernel

private def box12112_30_gram1190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1190_run32.bind (run row12112Orientation.signs 11 0xb172b14272b142b1b271b241b421429671b2b172b142))).map Grid.toRows)
private def box12112_30_gram1190_run64 : Option (Grid 12) := box12112_30_gram1190_run64Rows.map Grid.ofRows
private theorem box12112_30_gram1190_run64_eq : (box12112_30_gram1190_run32.bind (run row12112Orientation.signs 11 0xb172b14272b142b1b271b241b421429671b2b172b142)) = box12112_30_gram1190_run64 := by decide +kernel

private theorem box12112_30_gram1190_run : box12112_30_gram1182_right.bind (run row12112Orientation.signs 75 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b2636432403143214230b387403143214210439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032) = box12112_30_gram1190_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b2636432403143214230b387403143214210439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032 box12112_30_gram1190_run0_eq (run_from_eq row12112Orientation.signs 32 11 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b263 box12112_30_gram1190_run32_eq (box12112_30_gram1190_run64_eq))

def box12112_30_gram1190 : Tree 12 := .close 75 0xb172b14272b142b1b271b241b421429671b2b172b14272b1b261643042304296b172b1426432b2614031b421432140214296b1a4b172a1426432b261b42142304296b1a4b172a142b43264324031432142304296b2636432403143214230b387403143214210439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032
private theorem box12112_30_gram1190_checked : box12112_30_gram1190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1182_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1190_run (by decide +kernel)

def box12112_30_gram1182 : Tree 12 := .split 3 0x927172836582 3 6 (92198149702507) box12112_30_gram1183 box12112_30_gram1190
private theorem box12112_30_gram1182_checked : box12112_30_gram1182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1181_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1182_run box12112_30_gram1182_left_eq box12112_30_gram1182_right_eq box12112_30_gram1183_checked box12112_30_gram1190_checked

private def box12112_30_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1181_right.bind (run row12112Orientation.signs 4 0x8621816286328132))).map Grid.toRows)
private def box12112_30_gram1191_run0 : Option (Grid 12) := box12112_30_gram1191_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1191_run0_eq : (box12112_30_gram1181_right.bind (run row12112Orientation.signs 4 0x8621816286328132)) = box12112_30_gram1191_run0 := by decide +kernel

private theorem box12112_30_gram1191_run : box12112_30_gram1181_right.bind (run row12112Orientation.signs 4 0x8621816286328132) = box12112_30_gram1191_run0 :=
  box12112_30_gram1191_run0_eq

def box12112_30_gram1191 : Tree 12 := .close 4 0x8621816286328132
private theorem box12112_30_gram1191_checked : box12112_30_gram1191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1181_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1191_run (by decide +kernel)

def box12112_30_gram1181 : Tree 12 := .split 3 0x768386736132 2 8 (-74785813889195) box12112_30_gram1182 box12112_30_gram1191
private theorem box12112_30_gram1181_checked : box12112_30_gram1181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1133_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1181_run box12112_30_gram1181_left_eq box12112_30_gram1181_right_eq box12112_30_gram1182_checked box12112_30_gram1191_checked

def box12112_30_gram1133 : Tree 12 := .split 15 0x213042103210213032102130321021303210213061203210603272302130 3 6 (68734951703814) box12112_30_gram1134 box12112_30_gram1181
theorem box12112_30_gram1133_checked : box12112_30_gram1133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram963_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1133_run box12112_30_gram1133_left_eq box12112_30_gram1133_right_eq box12112_30_gram1134_checked box12112_30_gram1181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
