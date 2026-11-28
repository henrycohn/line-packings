module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram949_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_28_gram1089_run0 : Option (Grid 12) := box12112_28_gram1089_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1089_run0_eq : (box12112_28_gram949_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210613021303210603272302130)) = box12112_28_gram1089_run0 := by decide +kernel

private theorem box12112_28_gram1089_run : box12112_28_gram949_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210613021303210603272302130) = box12112_28_gram1089_run0 :=
  box12112_28_gram1089_run0_eq

private def box12112_28_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1089_run0 0 0 3 6 (68002921368468) false).map Grid.toRows)
private def box12112_28_gram1089_left : Option (Grid 12) := box12112_28_gram1089_leftRows.map Grid.ofRows
private theorem box12112_28_gram1089_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1089_run0 0 0 3 6 (68002921368468) false = box12112_28_gram1089_left := by decide +kernel

private def box12112_28_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1089_run0 0 0 3 6 (68002921368468) true).map Grid.toRows)
private def box12112_28_gram1089_right : Option (Grid 12) := box12112_28_gram1089_rightRows.map Grid.ofRows
private theorem box12112_28_gram1089_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1089_run0 0 0 3 6 (68002921368468) true = box12112_28_gram1089_right := by decide +kernel

private theorem box12112_28_gram1090_run : box12112_28_gram1089_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1089_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1089_left

private def box12112_28_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1089_left 0 0 2 8 (-73869947641293) false).map Grid.toRows)
private def box12112_28_gram1090_left : Option (Grid 12) := box12112_28_gram1090_leftRows.map Grid.ofRows
private theorem box12112_28_gram1090_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1089_left 0 0 2 8 (-73869947641293) false = box12112_28_gram1090_left := by decide +kernel

private def box12112_28_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1089_left 0 0 2 8 (-73869947641293) true).map Grid.toRows)
private def box12112_28_gram1090_right : Option (Grid 12) := box12112_28_gram1090_rightRows.map Grid.ofRows
private theorem box12112_28_gram1090_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1089_left 0 0 2 8 (-73869947641293) true = box12112_28_gram1090_right := by decide +kernel

private def box12112_28_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1090_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram1091_run0 : Option (Grid 12) := box12112_28_gram1091_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1091_run0_eq : (box12112_28_gram1090_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram1091_run0 := by decide +kernel

private theorem box12112_28_gram1091_run : box12112_28_gram1090_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram1091_run0 :=
  box12112_28_gram1091_run0_eq

private def box12112_28_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1091_run0 0 0 3 6 (44479290965040) false).map Grid.toRows)
private def box12112_28_gram1091_left : Option (Grid 12) := box12112_28_gram1091_leftRows.map Grid.ofRows
private theorem box12112_28_gram1091_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1091_run0 0 0 3 6 (44479290965040) false = box12112_28_gram1091_left := by decide +kernel

private def box12112_28_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1091_run0 0 0 3 6 (44479290965040) true).map Grid.toRows)
private def box12112_28_gram1091_right : Option (Grid 12) := box12112_28_gram1091_rightRows.map Grid.ofRows
private theorem box12112_28_gram1091_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1091_run0 0 0 3 6 (44479290965040) true = box12112_28_gram1091_right := by decide +kernel

private def box12112_28_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1091_left.bind (run row12112Orientation.signs 7 0x4251513251625062653261326032))).map Grid.toRows)
private def box12112_28_gram1092_run0 : Option (Grid 12) := box12112_28_gram1092_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1092_run0_eq : (box12112_28_gram1091_left.bind (run row12112Orientation.signs 7 0x4251513251625062653261326032)) = box12112_28_gram1092_run0 := by decide +kernel

private theorem box12112_28_gram1092_run : box12112_28_gram1091_left.bind (run row12112Orientation.signs 7 0x4251513251625062653261326032) = box12112_28_gram1092_run0 :=
  box12112_28_gram1092_run0_eq

private def box12112_28_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1092_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram1092_left : Option (Grid 12) := box12112_28_gram1092_leftRows.map Grid.ofRows
private theorem box12112_28_gram1092_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1092_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram1092_left := by decide +kernel

private def box12112_28_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1092_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram1092_right : Option (Grid 12) := box12112_28_gram1092_rightRows.map Grid.ofRows
private theorem box12112_28_gram1092_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1092_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram1092_right := by decide +kernel

private def box12112_28_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1092_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_28_gram1093_run0 : Option (Grid 12) := box12112_28_gram1093_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1093_run0_eq : (box12112_28_gram1092_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_28_gram1093_run0 := by decide +kernel

private theorem box12112_28_gram1093_run : box12112_28_gram1092_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_28_gram1093_run0 :=
  box12112_28_gram1093_run0_eq

private def box12112_28_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1093_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram1093_left : Option (Grid 12) := box12112_28_gram1093_leftRows.map Grid.ofRows
private theorem box12112_28_gram1093_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1093_run0 0 0 3 6 (32717475763326) false = box12112_28_gram1093_left := by decide +kernel

private def box12112_28_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1093_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram1093_right : Option (Grid 12) := box12112_28_gram1093_rightRows.map Grid.ofRows
private theorem box12112_28_gram1093_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1093_run0 0 0 3 6 (32717475763326) true = box12112_28_gram1093_right := by decide +kernel

private def box12112_28_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1093_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906286326032))).map Grid.toRows)
private def box12112_28_gram1094_run0 : Option (Grid 12) := box12112_28_gram1094_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1094_run0_eq : (box12112_28_gram1093_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906286326032)) = box12112_28_gram1094_run0 := by decide +kernel

private theorem box12112_28_gram1094_run : box12112_28_gram1093_left.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906286326032) = box12112_28_gram1094_run0 :=
  box12112_28_gram1094_run0_eq

private def box12112_28_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1094_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1094_left : Option (Grid 12) := box12112_28_gram1094_leftRows.map Grid.ofRows
private theorem box12112_28_gram1094_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1094_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1094_left := by decide +kernel

private def box12112_28_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1094_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1094_right : Option (Grid 12) := box12112_28_gram1094_rightRows.map Grid.ofRows
private theorem box12112_28_gram1094_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1094_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1094_right := by decide +kernel

private def box12112_28_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1094_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_28_gram1095_run0 : Option (Grid 12) := box12112_28_gram1095_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1095_run0_eq : (box12112_28_gram1094_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_28_gram1095_run0 := by decide +kernel

private theorem box12112_28_gram1095_run : box12112_28_gram1094_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_28_gram1095_run0 :=
  box12112_28_gram1095_run0_eq

def box12112_28_gram1095 : Tree 12 := .close 2 0x82968632
private theorem box12112_28_gram1095_checked : box12112_28_gram1095.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1094_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1095_run (by decide +kernel)

private def box12112_28_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1094_right.bind (run row12112Orientation.signs 19 0x6194643040314321439191839382936292868690906292868690906292868690906292719286))).map Grid.toRows)
private def box12112_28_gram1096_run0 : Option (Grid 12) := box12112_28_gram1096_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1096_run0_eq : (box12112_28_gram1094_right.bind (run row12112Orientation.signs 19 0x6194643040314321439191839382936292868690906292868690906292868690906292719286)) = box12112_28_gram1096_run0 := by decide +kernel

private theorem box12112_28_gram1096_run : box12112_28_gram1094_right.bind (run row12112Orientation.signs 19 0x6194643040314321439191839382936292868690906292868690906292868690906292719286) = box12112_28_gram1096_run0 :=
  box12112_28_gram1096_run0_eq

def box12112_28_gram1096 : Tree 12 := .close 19 0x6194643040314321439191839382936292868690906292868690906292868690906292719286
private theorem box12112_28_gram1096_checked : box12112_28_gram1096.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1094_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1096_run (by decide +kernel)

def box12112_28_gram1094 : Tree 12 := .split 10 0x8690907170637683918386739362906286326032 2 8 (-107688636678230) box12112_28_gram1095 box12112_28_gram1096
private theorem box12112_28_gram1094_checked : box12112_28_gram1094.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1093_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1094_run box12112_28_gram1094_left_eq box12112_28_gram1094_right_eq box12112_28_gram1095_checked box12112_28_gram1096_checked

private def box12112_28_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1093_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032))).map Grid.toRows)
private def box12112_28_gram1097_run0 : Option (Grid 12) := box12112_28_gram1097_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1097_run0_eq : (box12112_28_gram1093_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032)) = box12112_28_gram1097_run0 := by decide +kernel

private theorem box12112_28_gram1097_run : box12112_28_gram1093_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032) = box12112_28_gram1097_run0 :=
  box12112_28_gram1097_run0_eq

private def box12112_28_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1097_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1097_left : Option (Grid 12) := box12112_28_gram1097_leftRows.map Grid.ofRows
private theorem box12112_28_gram1097_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1097_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1097_left := by decide +kernel

private def box12112_28_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1097_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1097_right : Option (Grid 12) := box12112_28_gram1097_rightRows.map Grid.ofRows
private theorem box12112_28_gram1097_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1097_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1097_right := by decide +kernel

private def box12112_28_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1097_left.bind (run row12112Orientation.signs 6 0x972192867283918386328132))).map Grid.toRows)
private def box12112_28_gram1098_run0 : Option (Grid 12) := box12112_28_gram1098_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1098_run0_eq : (box12112_28_gram1097_left.bind (run row12112Orientation.signs 6 0x972192867283918386328132)) = box12112_28_gram1098_run0 := by decide +kernel

private theorem box12112_28_gram1098_run : box12112_28_gram1097_left.bind (run row12112Orientation.signs 6 0x972192867283918386328132) = box12112_28_gram1098_run0 :=
  box12112_28_gram1098_run0_eq

def box12112_28_gram1098 : Tree 12 := .close 6 0x972192867283918386328132
private theorem box12112_28_gram1098_checked : box12112_28_gram1098.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1097_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1098_run (by decide +kernel)

private theorem box12112_28_gram1099_run : box12112_28_gram1097_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1097_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1097_right

private def box12112_28_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1097_right 0 0 2 3 (98486365403642) false).map Grid.toRows)
private def box12112_28_gram1099_left : Option (Grid 12) := box12112_28_gram1099_leftRows.map Grid.ofRows
private theorem box12112_28_gram1099_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1097_right 0 0 2 3 (98486365403642) false = box12112_28_gram1099_left := by decide +kernel

private def box12112_28_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1097_right 0 0 2 3 (98486365403642) true).map Grid.toRows)
private def box12112_28_gram1099_right : Option (Grid 12) := box12112_28_gram1099_rightRows.map Grid.ofRows
private theorem box12112_28_gram1099_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1097_right 0 0 2 3 (98486365403642) true = box12112_28_gram1099_right := by decide +kernel

private def box12112_28_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1099_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130))).map Grid.toRows)
private def box12112_28_gram1100_run0 : Option (Grid 12) := box12112_28_gram1100_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1100_run0_eq : (box12112_28_gram1099_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130)) = box12112_28_gram1100_run0 := by decide +kernel

private theorem box12112_28_gram1100_run : box12112_28_gram1099_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130) = box12112_28_gram1100_run0 :=
  box12112_28_gram1100_run0_eq

def box12112_28_gram1100 : Tree 12 := .close 7 0x6194643040314321431040212130
private theorem box12112_28_gram1100_checked : box12112_28_gram1100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1099_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1100_run (by decide +kernel)

private def box12112_28_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1099_right.bind (run row12112Orientation.signs 13 0x8096906290719286918371837063936286327632813260322130))).map Grid.toRows)
private def box12112_28_gram1101_run0 : Option (Grid 12) := box12112_28_gram1101_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1101_run0_eq : (box12112_28_gram1099_right.bind (run row12112Orientation.signs 13 0x8096906290719286918371837063936286327632813260322130)) = box12112_28_gram1101_run0 := by decide +kernel

private theorem box12112_28_gram1101_run : box12112_28_gram1099_right.bind (run row12112Orientation.signs 13 0x8096906290719286918371837063936286327632813260322130) = box12112_28_gram1101_run0 :=
  box12112_28_gram1101_run0_eq

def box12112_28_gram1101 : Tree 12 := .close 13 0x8096906290719286918371837063936286327632813260322130
private theorem box12112_28_gram1101_checked : box12112_28_gram1101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1099_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1101_run (by decide +kernel)

def box12112_28_gram1099 : Tree 12 := .split 0 0x0 2 3 (98486365403642) box12112_28_gram1100 box12112_28_gram1101
private theorem box12112_28_gram1099_checked : box12112_28_gram1099.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1097_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1099_run box12112_28_gram1099_left_eq box12112_28_gram1099_right_eq box12112_28_gram1100_checked box12112_28_gram1101_checked

def box12112_28_gram1097 : Tree 12 := .split 9 0x869090717063768391838673936290626032 2 8 (-107688636678230) box12112_28_gram1098 box12112_28_gram1099
private theorem box12112_28_gram1097_checked : box12112_28_gram1097.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1093_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1097_run box12112_28_gram1097_left_eq box12112_28_gram1097_right_eq box12112_28_gram1098_checked box12112_28_gram1099_checked

def box12112_28_gram1093 : Tree 12 := .split 3 0x927172838132 3 6 (32717475763326) box12112_28_gram1094 box12112_28_gram1097
private theorem box12112_28_gram1093_checked : box12112_28_gram1093.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1092_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1093_run box12112_28_gram1093_left_eq box12112_28_gram1093_right_eq box12112_28_gram1094_checked box12112_28_gram1097_checked

private def box12112_28_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1092_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram1102_run0 : Option (Grid 12) := box12112_28_gram1102_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1102_run0_eq : (box12112_28_gram1092_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram1102_run0 := by decide +kernel

private theorem box12112_28_gram1102_run : box12112_28_gram1092_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram1102_run0 :=
  box12112_28_gram1102_run0_eq

private def box12112_28_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1102_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram1102_left : Option (Grid 12) := box12112_28_gram1102_leftRows.map Grid.ofRows
private theorem box12112_28_gram1102_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1102_run0 0 0 3 6 (32717475763326) false = box12112_28_gram1102_left := by decide +kernel

private def box12112_28_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1102_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram1102_right : Option (Grid 12) := box12112_28_gram1102_rightRows.map Grid.ofRows
private theorem box12112_28_gram1102_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1102_run0 0 0 3 6 (32717475763326) true = box12112_28_gram1102_right := by decide +kernel

private def box12112_28_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1102_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_28_gram1103_run0 : Option (Grid 12) := box12112_28_gram1103_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1103_run0_eq : (box12112_28_gram1102_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_28_gram1103_run0 := by decide +kernel

private theorem box12112_28_gram1103_run : box12112_28_gram1102_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_28_gram1103_run0 :=
  box12112_28_gram1103_run0_eq

private def box12112_28_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1103_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram1103_left : Option (Grid 12) := box12112_28_gram1103_leftRows.map Grid.ofRows
private theorem box12112_28_gram1103_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1103_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram1103_left := by decide +kernel

private def box12112_28_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1103_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram1103_right : Option (Grid 12) := box12112_28_gram1103_rightRows.map Grid.ofRows
private theorem box12112_28_gram1103_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1103_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram1103_right := by decide +kernel

private theorem box12112_28_gram1104_run : box12112_28_gram1103_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1103_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1103_left

private def box12112_28_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1103_left 0 0 2 3 (98486365403642) false).map Grid.toRows)
private def box12112_28_gram1104_left : Option (Grid 12) := box12112_28_gram1104_leftRows.map Grid.ofRows
private theorem box12112_28_gram1104_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1103_left 0 0 2 3 (98486365403642) false = box12112_28_gram1104_left := by decide +kernel

private def box12112_28_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1103_left 0 0 2 3 (98486365403642) true).map Grid.toRows)
private def box12112_28_gram1104_right : Option (Grid 12) := box12112_28_gram1104_rightRows.map Grid.ofRows
private theorem box12112_28_gram1104_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1103_left 0 0 2 3 (98486365403642) true = box12112_28_gram1104_right := by decide +kernel

private def box12112_28_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1104_left.bind (run row12112Orientation.signs 19 0x6194648391838453538293628632813292714321862053204310508286528032603240212130))).map Grid.toRows)
private def box12112_28_gram1105_run0 : Option (Grid 12) := box12112_28_gram1105_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1105_run0_eq : (box12112_28_gram1104_left.bind (run row12112Orientation.signs 19 0x6194648391838453538293628632813292714321862053204310508286528032603240212130)) = box12112_28_gram1105_run0 := by decide +kernel

private theorem box12112_28_gram1105_run : box12112_28_gram1104_left.bind (run row12112Orientation.signs 19 0x6194648391838453538293628632813292714321862053204310508286528032603240212130) = box12112_28_gram1105_run0 :=
  box12112_28_gram1105_run0_eq

def box12112_28_gram1105 : Tree 12 := .close 19 0x6194648391838453538293628632813292714321862053204310508286528032603240212130
private theorem box12112_28_gram1105_checked : box12112_28_gram1105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1104_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1105_run (by decide +kernel)

private def box12112_28_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1104_right.bind (run row12112Orientation.signs 17 0x91649183936281326132643040314321402121304310421032106032927140212130))).map Grid.toRows)
private def box12112_28_gram1106_run0 : Option (Grid 12) := box12112_28_gram1106_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1106_run0_eq : (box12112_28_gram1104_right.bind (run row12112Orientation.signs 17 0x91649183936281326132643040314321402121304310421032106032927140212130)) = box12112_28_gram1106_run0 := by decide +kernel

private theorem box12112_28_gram1106_run : box12112_28_gram1104_right.bind (run row12112Orientation.signs 17 0x91649183936281326132643040314321402121304310421032106032927140212130) = box12112_28_gram1106_run0 :=
  box12112_28_gram1106_run0_eq

def box12112_28_gram1106 : Tree 12 := .close 17 0x91649183936281326132643040314321402121304310421032106032927140212130
private theorem box12112_28_gram1106_checked : box12112_28_gram1106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1104_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1106_run (by decide +kernel)

def box12112_28_gram1104 : Tree 12 := .split 0 0x0 2 3 (98486365403642) box12112_28_gram1105 box12112_28_gram1106
private theorem box12112_28_gram1104_checked : box12112_28_gram1104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1103_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1104_run box12112_28_gram1104_left_eq box12112_28_gram1104_right_eq box12112_28_gram1105_checked box12112_28_gram1106_checked

private def box12112_28_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1103_right.bind (run row12112Orientation.signs 15 0x619464838453918292714321431086328621532140214285518286528132))).map Grid.toRows)
private def box12112_28_gram1107_run0 : Option (Grid 12) := box12112_28_gram1107_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1107_run0_eq : (box12112_28_gram1103_right.bind (run row12112Orientation.signs 15 0x619464838453918292714321431086328621532140214285518286528132)) = box12112_28_gram1107_run0 := by decide +kernel

private theorem box12112_28_gram1107_run : box12112_28_gram1103_right.bind (run row12112Orientation.signs 15 0x619464838453918292714321431086328621532140214285518286528132) = box12112_28_gram1107_run0 :=
  box12112_28_gram1107_run0_eq

def box12112_28_gram1107 : Tree 12 := .close 15 0x619464838453918292714321431086328621532140214285518286528132
private theorem box12112_28_gram1107_checked : box12112_28_gram1107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1103_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1107_run (by decide +kernel)

def box12112_28_gram1103 : Tree 12 := .split 1 0x6132 2 8 (-85142843986939) box12112_28_gram1104 box12112_28_gram1107
private theorem box12112_28_gram1103_checked : box12112_28_gram1103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1102_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1103_run box12112_28_gram1103_left_eq box12112_28_gram1103_right_eq box12112_28_gram1104_checked box12112_28_gram1107_checked

private def box12112_28_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1102_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_28_gram1108_run0 : Option (Grid 12) := box12112_28_gram1108_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1108_run0_eq : (box12112_28_gram1102_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_28_gram1108_run0 := by decide +kernel

private theorem box12112_28_gram1108_run : box12112_28_gram1102_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_28_gram1108_run0 :=
  box12112_28_gram1108_run0_eq

private def box12112_28_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1108_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram1108_left : Option (Grid 12) := box12112_28_gram1108_leftRows.map Grid.ofRows
private theorem box12112_28_gram1108_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1108_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram1108_left := by decide +kernel

private def box12112_28_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1108_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram1108_right : Option (Grid 12) := box12112_28_gram1108_rightRows.map Grid.ofRows
private theorem box12112_28_gram1108_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1108_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram1108_right := by decide +kernel

private theorem box12112_28_gram1109_run : box12112_28_gram1108_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1108_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1108_left

private def box12112_28_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1108_left 0 0 2 3 (98486365403642) false).map Grid.toRows)
private def box12112_28_gram1109_left : Option (Grid 12) := box12112_28_gram1109_leftRows.map Grid.ofRows
private theorem box12112_28_gram1109_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1108_left 0 0 2 3 (98486365403642) false = box12112_28_gram1109_left := by decide +kernel

private def box12112_28_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1108_left 0 0 2 3 (98486365403642) true).map Grid.toRows)
private def box12112_28_gram1109_right : Option (Grid 12) := box12112_28_gram1109_rightRows.map Grid.ofRows
private theorem box12112_28_gram1109_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1108_left 0 0 2 3 (98486365403642) true = box12112_28_gram1109_right := by decide +kernel

private def box12112_28_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1109_left.bind (run row12112Orientation.signs 20 0x61946483918384535382936286329271432186205320431050828652813261328032603240212130))).map Grid.toRows)
private def box12112_28_gram1110_run0 : Option (Grid 12) := box12112_28_gram1110_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1110_run0_eq : (box12112_28_gram1109_left.bind (run row12112Orientation.signs 20 0x61946483918384535382936286329271432186205320431050828652813261328032603240212130)) = box12112_28_gram1110_run0 := by decide +kernel

private theorem box12112_28_gram1110_run : box12112_28_gram1109_left.bind (run row12112Orientation.signs 20 0x61946483918384535382936286329271432186205320431050828652813261328032603240212130) = box12112_28_gram1110_run0 :=
  box12112_28_gram1110_run0_eq

def box12112_28_gram1110 : Tree 12 := .close 20 0x61946483918384535382936286329271432186205320431050828652813261328032603240212130
private theorem box12112_28_gram1110_checked : box12112_28_gram1110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1109_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1110_run (by decide +kernel)

private def box12112_28_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1109_right.bind (run row12112Orientation.signs 17 0x91646430918340639362813261326032403143212130431042103210927140212130))).map Grid.toRows)
private def box12112_28_gram1111_run0 : Option (Grid 12) := box12112_28_gram1111_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1111_run0_eq : (box12112_28_gram1109_right.bind (run row12112Orientation.signs 17 0x91646430918340639362813261326032403143212130431042103210927140212130)) = box12112_28_gram1111_run0 := by decide +kernel

private theorem box12112_28_gram1111_run : box12112_28_gram1109_right.bind (run row12112Orientation.signs 17 0x91646430918340639362813261326032403143212130431042103210927140212130) = box12112_28_gram1111_run0 :=
  box12112_28_gram1111_run0_eq

def box12112_28_gram1111 : Tree 12 := .close 17 0x91646430918340639362813261326032403143212130431042103210927140212130
private theorem box12112_28_gram1111_checked : box12112_28_gram1111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1109_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1111_run (by decide +kernel)

def box12112_28_gram1109 : Tree 12 := .split 0 0x0 2 3 (98486365403642) box12112_28_gram1110 box12112_28_gram1111
private theorem box12112_28_gram1109_checked : box12112_28_gram1109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1108_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1109_run box12112_28_gram1109_left_eq box12112_28_gram1109_right_eq box12112_28_gram1110_checked box12112_28_gram1111_checked

private def box12112_28_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1108_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132))).map Grid.toRows)
private def box12112_28_gram1112_run0 : Option (Grid 12) := box12112_28_gram1112_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1112_run0_eq : (box12112_28_gram1108_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132)) = box12112_28_gram1112_run0 := by decide +kernel

private theorem box12112_28_gram1112_run : box12112_28_gram1108_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132) = box12112_28_gram1112_run0 :=
  box12112_28_gram1112_run0_eq

def box12112_28_gram1112 : Tree 12 := .close 13 0x6194918264818431432143109286863286214021428586528132
private theorem box12112_28_gram1112_checked : box12112_28_gram1112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1108_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1112_run (by decide +kernel)

def box12112_28_gram1108 : Tree 12 := .split 1 0x6132 2 8 (-85142843986939) box12112_28_gram1109 box12112_28_gram1112
private theorem box12112_28_gram1108_checked : box12112_28_gram1108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1102_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1108_run box12112_28_gram1108_left_eq box12112_28_gram1108_right_eq box12112_28_gram1109_checked box12112_28_gram1112_checked

def box12112_28_gram1102 : Tree 12 := .split 1 0x4285 3 6 (32717475763326) box12112_28_gram1103 box12112_28_gram1108
private theorem box12112_28_gram1102_checked : box12112_28_gram1102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1092_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1102_run box12112_28_gram1102_left_eq box12112_28_gram1102_right_eq box12112_28_gram1103_checked box12112_28_gram1108_checked

def box12112_28_gram1092 : Tree 12 := .split 7 0x4251513251625062653261326032 2 8 (-96415740332584) box12112_28_gram1093 box12112_28_gram1102
private theorem box12112_28_gram1092_checked : box12112_28_gram1092.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1091_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1092_run box12112_28_gram1092_left_eq box12112_28_gram1092_right_eq box12112_28_gram1093_checked box12112_28_gram1102_checked

private def box12112_28_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1091_right.bind (run row12112Orientation.signs 10 0x9163936292714251513250635162653261326032))).map Grid.toRows)
private def box12112_28_gram1113_run0 : Option (Grid 12) := box12112_28_gram1113_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1113_run0_eq : (box12112_28_gram1091_right.bind (run row12112Orientation.signs 10 0x9163936292714251513250635162653261326032)) = box12112_28_gram1113_run0 := by decide +kernel

private theorem box12112_28_gram1113_run : box12112_28_gram1091_right.bind (run row12112Orientation.signs 10 0x9163936292714251513250635162653261326032) = box12112_28_gram1113_run0 :=
  box12112_28_gram1113_run0_eq

private def box12112_28_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1113_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram1113_left : Option (Grid 12) := box12112_28_gram1113_leftRows.map Grid.ofRows
private theorem box12112_28_gram1113_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1113_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram1113_left := by decide +kernel

private def box12112_28_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1113_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram1113_right : Option (Grid 12) := box12112_28_gram1113_rightRows.map Grid.ofRows
private theorem box12112_28_gram1113_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1113_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram1113_right := by decide +kernel

private def box12112_28_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1113_left.bind (run row12112Orientation.signs 3 0x927175217283))).map Grid.toRows)
private def box12112_28_gram1114_run0 : Option (Grid 12) := box12112_28_gram1114_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1114_run0_eq : (box12112_28_gram1113_left.bind (run row12112Orientation.signs 3 0x927175217283)) = box12112_28_gram1114_run0 := by decide +kernel

private theorem box12112_28_gram1114_run : box12112_28_gram1113_left.bind (run row12112Orientation.signs 3 0x927175217283) = box12112_28_gram1114_run0 :=
  box12112_28_gram1114_run0_eq

private def box12112_28_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1114_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram1114_left : Option (Grid 12) := box12112_28_gram1114_leftRows.map Grid.ofRows
private theorem box12112_28_gram1114_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1114_run0 0 0 3 6 (56241106166754) false = box12112_28_gram1114_left := by decide +kernel

private def box12112_28_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1114_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram1114_right : Option (Grid 12) := box12112_28_gram1114_rightRows.map Grid.ofRows
private theorem box12112_28_gram1114_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1114_run0 0 0 3 6 (56241106166754) true = box12112_28_gram1114_right := by decide +kernel

private def box12112_28_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1114_left.bind (run row12112Orientation.signs 3 0x706376326032))).map Grid.toRows)
private def box12112_28_gram1115_run0 : Option (Grid 12) := box12112_28_gram1115_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1115_run0_eq : (box12112_28_gram1114_left.bind (run row12112Orientation.signs 3 0x706376326032)) = box12112_28_gram1115_run0 := by decide +kernel

private theorem box12112_28_gram1115_run : box12112_28_gram1114_left.bind (run row12112Orientation.signs 3 0x706376326032) = box12112_28_gram1115_run0 :=
  box12112_28_gram1115_run0_eq

private def box12112_28_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1115_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1115_left : Option (Grid 12) := box12112_28_gram1115_leftRows.map Grid.ofRows
private theorem box12112_28_gram1115_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1115_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1115_left := by decide +kernel

private def box12112_28_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1115_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1115_right : Option (Grid 12) := box12112_28_gram1115_rightRows.map Grid.ofRows
private theorem box12112_28_gram1115_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1115_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1115_right := by decide +kernel

private def box12112_28_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1115_left.bind (run row12112Orientation.signs 10 0x8096906290717031902192869183718386328132))).map Grid.toRows)
private def box12112_28_gram1116_run0 : Option (Grid 12) := box12112_28_gram1116_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1116_run0_eq : (box12112_28_gram1115_left.bind (run row12112Orientation.signs 10 0x8096906290717031902192869183718386328132)) = box12112_28_gram1116_run0 := by decide +kernel

private theorem box12112_28_gram1116_run : box12112_28_gram1115_left.bind (run row12112Orientation.signs 10 0x8096906290717031902192869183718386328132) = box12112_28_gram1116_run0 :=
  box12112_28_gram1116_run0_eq

def box12112_28_gram1116 : Tree 12 := .close 10 0x8096906290717031902192869183718386328132
private theorem box12112_28_gram1116_checked : box12112_28_gram1116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1115_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1116_run (by decide +kernel)

private theorem box12112_28_gram1117_run : box12112_28_gram1115_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1115_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1115_right

private def box12112_28_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1115_right 0 0 2 3 (98486365403642) false).map Grid.toRows)
private def box12112_28_gram1117_left : Option (Grid 12) := box12112_28_gram1117_leftRows.map Grid.ofRows
private theorem box12112_28_gram1117_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1115_right 0 0 2 3 (98486365403642) false = box12112_28_gram1117_left := by decide +kernel

private def box12112_28_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1115_right 0 0 2 3 (98486365403642) true).map Grid.toRows)
private def box12112_28_gram1117_right : Option (Grid 12) := box12112_28_gram1117_rightRows.map Grid.ofRows
private theorem box12112_28_gram1117_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1115_right 0 0 2 3 (98486365403642) true = box12112_28_gram1117_right := by decide +kernel

private def box12112_28_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1117_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091838132613240212130))).map Grid.toRows)
private def box12112_28_gram1118_run0 : Option (Grid 12) := box12112_28_gram1118_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1118_run0_eq : (box12112_28_gram1117_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091838132613240212130)) = box12112_28_gram1118_run0 := by decide +kernel

private theorem box12112_28_gram1118_run : box12112_28_gram1117_left.bind (run row12112Orientation.signs 10 0x6194643040314321431091838132613240212130) = box12112_28_gram1118_run0 :=
  box12112_28_gram1118_run0_eq

def box12112_28_gram1118 : Tree 12 := .close 10 0x6194643040314321431091838132613240212130
private theorem box12112_28_gram1118_checked : box12112_28_gram1118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1117_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1118_run (by decide +kernel)

private def box12112_28_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1117_right.bind (run row12112Orientation.signs 10 0x6194918381326132643040314321431040212130))).map Grid.toRows)
private def box12112_28_gram1119_run0 : Option (Grid 12) := box12112_28_gram1119_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1119_run0_eq : (box12112_28_gram1117_right.bind (run row12112Orientation.signs 10 0x6194918381326132643040314321431040212130)) = box12112_28_gram1119_run0 := by decide +kernel

private theorem box12112_28_gram1119_run : box12112_28_gram1117_right.bind (run row12112Orientation.signs 10 0x6194918381326132643040314321431040212130) = box12112_28_gram1119_run0 :=
  box12112_28_gram1119_run0_eq

def box12112_28_gram1119 : Tree 12 := .close 10 0x6194918381326132643040314321431040212130
private theorem box12112_28_gram1119_checked : box12112_28_gram1119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1117_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1119_run (by decide +kernel)

def box12112_28_gram1117 : Tree 12 := .split 0 0x0 2 3 (98486365403642) box12112_28_gram1118 box12112_28_gram1119
private theorem box12112_28_gram1117_checked : box12112_28_gram1117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1115_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1117_run box12112_28_gram1117_left_eq box12112_28_gram1117_right_eq box12112_28_gram1118_checked box12112_28_gram1119_checked

def box12112_28_gram1115 : Tree 12 := .split 3 0x706376326032 2 8 (-107688636678230) box12112_28_gram1116 box12112_28_gram1117
private theorem box12112_28_gram1115_checked : box12112_28_gram1115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1114_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1115_run box12112_28_gram1115_left_eq box12112_28_gram1115_right_eq box12112_28_gram1116_checked box12112_28_gram1117_checked

private def box12112_28_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1114_right.bind (run row12112Orientation.signs 10 0x8690907186737063936276839162906261326032))).map Grid.toRows)
private def box12112_28_gram1120_run0 : Option (Grid 12) := box12112_28_gram1120_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1120_run0_eq : (box12112_28_gram1114_right.bind (run row12112Orientation.signs 10 0x8690907186737063936276839162906261326032)) = box12112_28_gram1120_run0 := by decide +kernel

private theorem box12112_28_gram1120_run : box12112_28_gram1114_right.bind (run row12112Orientation.signs 10 0x8690907186737063936276839162906261326032) = box12112_28_gram1120_run0 :=
  box12112_28_gram1120_run0_eq

private def box12112_28_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1120_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1120_left : Option (Grid 12) := box12112_28_gram1120_leftRows.map Grid.ofRows
private theorem box12112_28_gram1120_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1120_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1120_left := by decide +kernel

private def box12112_28_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1120_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1120_right : Option (Grid 12) := box12112_28_gram1120_rightRows.map Grid.ofRows
private theorem box12112_28_gram1120_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1120_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1120_right := by decide +kernel

private def box12112_28_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1120_left.bind (run row12112Orientation.signs 23 0x81968193918386929382936292719286728597839183869275829382936292719286728572839183718386328132))).map Grid.toRows)
private def box12112_28_gram1121_run0 : Option (Grid 12) := box12112_28_gram1121_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1121_run0_eq : (box12112_28_gram1120_left.bind (run row12112Orientation.signs 23 0x81968193918386929382936292719286728597839183869275829382936292719286728572839183718386328132)) = box12112_28_gram1121_run0 := by decide +kernel

private theorem box12112_28_gram1121_run : box12112_28_gram1120_left.bind (run row12112Orientation.signs 23 0x81968193918386929382936292719286728597839183869275829382936292719286728572839183718386328132) = box12112_28_gram1121_run0 :=
  box12112_28_gram1121_run0_eq

def box12112_28_gram1121 : Tree 12 := .close 23 0x81968193918386929382936292719286728597839183869275829382936292719286728572839183718386328132
private theorem box12112_28_gram1121_checked : box12112_28_gram1121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1120_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1121_run (by decide +kernel)

private theorem box12112_28_gram1122_run : box12112_28_gram1120_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1120_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1120_right

private def box12112_28_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1120_right 0 0 2 3 (98486365403642) false).map Grid.toRows)
private def box12112_28_gram1122_left : Option (Grid 12) := box12112_28_gram1122_leftRows.map Grid.ofRows
private theorem box12112_28_gram1122_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1120_right 0 0 2 3 (98486365403642) false = box12112_28_gram1122_left := by decide +kernel

private def box12112_28_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1120_right 0 0 2 3 (98486365403642) true).map Grid.toRows)
private def box12112_28_gram1122_right : Option (Grid 12) := box12112_28_gram1122_rightRows.map Grid.ofRows
private theorem box12112_28_gram1122_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1120_right 0 0 2 3 (98486365403642) true = box12112_28_gram1122_right := by decide +kernel

private def box12112_28_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1122_left.bind (run row12112Orientation.signs 9 0x619464304063403143214310613240212130))).map Grid.toRows)
private def box12112_28_gram1123_run0 : Option (Grid 12) := box12112_28_gram1123_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1123_run0_eq : (box12112_28_gram1122_left.bind (run row12112Orientation.signs 9 0x619464304063403143214310613240212130)) = box12112_28_gram1123_run0 := by decide +kernel

private theorem box12112_28_gram1123_run : box12112_28_gram1122_left.bind (run row12112Orientation.signs 9 0x619464304063403143214310613240212130) = box12112_28_gram1123_run0 :=
  box12112_28_gram1123_run0_eq

def box12112_28_gram1123 : Tree 12 := .close 9 0x619464304063403143214310613240212130
private theorem box12112_28_gram1123_checked : box12112_28_gram1123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1122_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1123_run (by decide +kernel)

private def box12112_28_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1122_right.bind (run row12112Orientation.signs 8 0x61946430613240314321431040212130))).map Grid.toRows)
private def box12112_28_gram1124_run0 : Option (Grid 12) := box12112_28_gram1124_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1124_run0_eq : (box12112_28_gram1122_right.bind (run row12112Orientation.signs 8 0x61946430613240314321431040212130)) = box12112_28_gram1124_run0 := by decide +kernel

private theorem box12112_28_gram1124_run : box12112_28_gram1122_right.bind (run row12112Orientation.signs 8 0x61946430613240314321431040212130) = box12112_28_gram1124_run0 :=
  box12112_28_gram1124_run0_eq

def box12112_28_gram1124 : Tree 12 := .close 8 0x61946430613240314321431040212130
private theorem box12112_28_gram1124_checked : box12112_28_gram1124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1122_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1124_run (by decide +kernel)

def box12112_28_gram1122 : Tree 12 := .split 0 0x0 2 3 (98486365403642) box12112_28_gram1123 box12112_28_gram1124
private theorem box12112_28_gram1122_checked : box12112_28_gram1122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1120_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1122_run box12112_28_gram1122_left_eq box12112_28_gram1122_right_eq box12112_28_gram1123_checked box12112_28_gram1124_checked

def box12112_28_gram1120 : Tree 12 := .split 10 0x8690907186737063936276839162906261326032 2 8 (-107688636678230) box12112_28_gram1121 box12112_28_gram1122
private theorem box12112_28_gram1120_checked : box12112_28_gram1120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1114_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1120_run box12112_28_gram1120_left_eq box12112_28_gram1120_right_eq box12112_28_gram1121_checked box12112_28_gram1122_checked

def box12112_28_gram1114 : Tree 12 := .split 3 0x927175217283 3 6 (56241106166754) box12112_28_gram1115 box12112_28_gram1120
private theorem box12112_28_gram1114_checked : box12112_28_gram1114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1113_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1114_run box12112_28_gram1114_left_eq box12112_28_gram1114_right_eq box12112_28_gram1115_checked box12112_28_gram1120_checked

private def box12112_28_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1113_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram1125_run0 : Option (Grid 12) := box12112_28_gram1125_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1125_run0_eq : (box12112_28_gram1113_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram1125_run0 := by decide +kernel

private theorem box12112_28_gram1125_run : box12112_28_gram1113_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram1125_run0 :=
  box12112_28_gram1125_run0_eq

private def box12112_28_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1125_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram1125_left : Option (Grid 12) := box12112_28_gram1125_leftRows.map Grid.ofRows
private theorem box12112_28_gram1125_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1125_run0 0 0 3 6 (56241106166754) false = box12112_28_gram1125_left := by decide +kernel

private def box12112_28_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1125_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram1125_right : Option (Grid 12) := box12112_28_gram1125_rightRows.map Grid.ofRows
private theorem box12112_28_gram1125_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1125_run0 0 0 3 6 (56241106166754) true = box12112_28_gram1125_right := by decide +kernel

private def box12112_28_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1125_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_28_gram1126_run0 : Option (Grid 12) := box12112_28_gram1126_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1126_run0_eq : (box12112_28_gram1125_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_28_gram1126_run0 := by decide +kernel

private theorem box12112_28_gram1126_run : box12112_28_gram1125_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_28_gram1126_run0 :=
  box12112_28_gram1126_run0_eq

private def box12112_28_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1126_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram1126_left : Option (Grid 12) := box12112_28_gram1126_leftRows.map Grid.ofRows
private theorem box12112_28_gram1126_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1126_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram1126_left := by decide +kernel

private def box12112_28_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1126_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram1126_right : Option (Grid 12) := box12112_28_gram1126_rightRows.map Grid.ofRows
private theorem box12112_28_gram1126_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1126_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram1126_right := by decide +kernel

private theorem box12112_28_gram1127_run : box12112_28_gram1126_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1126_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1126_left

private def box12112_28_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1126_left 0 0 2 3 (98486365403642) false).map Grid.toRows)
private def box12112_28_gram1127_left : Option (Grid 12) := box12112_28_gram1127_leftRows.map Grid.ofRows
private theorem box12112_28_gram1127_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1126_left 0 0 2 3 (98486365403642) false = box12112_28_gram1127_left := by decide +kernel

private def box12112_28_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1126_left 0 0 2 3 (98486365403642) true).map Grid.toRows)
private def box12112_28_gram1127_right : Option (Grid 12) := box12112_28_gram1127_rightRows.map Grid.ofRows
private theorem box12112_28_gram1127_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1126_left 0 0 2 3 (98486365403642) true = box12112_28_gram1127_right := by decide +kernel

private def box12112_28_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1127_left.bind (run row12112Orientation.signs 19 0x6321619464838453538286324321862053204310421050829162865261328032603240212130))).map Grid.toRows)
private def box12112_28_gram1128_run0 : Option (Grid 12) := box12112_28_gram1128_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1128_run0_eq : (box12112_28_gram1127_left.bind (run row12112Orientation.signs 19 0x6321619464838453538286324321862053204310421050829162865261328032603240212130)) = box12112_28_gram1128_run0 := by decide +kernel

private theorem box12112_28_gram1128_run : box12112_28_gram1127_left.bind (run row12112Orientation.signs 19 0x6321619464838453538286324321862053204310421050829162865261328032603240212130) = box12112_28_gram1128_run0 :=
  box12112_28_gram1128_run0_eq

def box12112_28_gram1128 : Tree 12 := .close 19 0x6321619464838453538286324321862053204310421050829162865261328032603240212130
private theorem box12112_28_gram1128_checked : box12112_28_gram1128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1127_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1128_run (by decide +kernel)

private def box12112_28_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1127_right.bind (run row12112Orientation.signs 10 0x6194916261326430403143214310927140212130))).map Grid.toRows)
private def box12112_28_gram1129_run0 : Option (Grid 12) := box12112_28_gram1129_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1129_run0_eq : (box12112_28_gram1127_right.bind (run row12112Orientation.signs 10 0x6194916261326430403143214310927140212130)) = box12112_28_gram1129_run0 := by decide +kernel

private theorem box12112_28_gram1129_run : box12112_28_gram1127_right.bind (run row12112Orientation.signs 10 0x6194916261326430403143214310927140212130) = box12112_28_gram1129_run0 :=
  box12112_28_gram1129_run0_eq

def box12112_28_gram1129 : Tree 12 := .close 10 0x6194916261326430403143214310927140212130
private theorem box12112_28_gram1129_checked : box12112_28_gram1129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1127_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1129_run (by decide +kernel)

def box12112_28_gram1127 : Tree 12 := .split 0 0x0 2 3 (98486365403642) box12112_28_gram1128 box12112_28_gram1129
private theorem box12112_28_gram1127_checked : box12112_28_gram1127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1126_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1127_run box12112_28_gram1127_left_eq box12112_28_gram1127_right_eq box12112_28_gram1128_checked box12112_28_gram1129_checked

private def box12112_28_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1126_right.bind (run row12112Orientation.signs 22 0x6154514354828462436264324281425184314321431054969586658286328621532140214285518286528132))).map Grid.toRows)
private def box12112_28_gram1130_run0 : Option (Grid 12) := box12112_28_gram1130_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1130_run0_eq : (box12112_28_gram1126_right.bind (run row12112Orientation.signs 22 0x6154514354828462436264324281425184314321431054969586658286328621532140214285518286528132)) = box12112_28_gram1130_run0 := by decide +kernel

private theorem box12112_28_gram1130_run : box12112_28_gram1126_right.bind (run row12112Orientation.signs 22 0x6154514354828462436264324281425184314321431054969586658286328621532140214285518286528132) = box12112_28_gram1130_run0 :=
  box12112_28_gram1130_run0_eq

def box12112_28_gram1130 : Tree 12 := .close 22 0x6154514354828462436264324281425184314321431054969586658286328621532140214285518286528132
private theorem box12112_28_gram1130_checked : box12112_28_gram1130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1126_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1130_run (by decide +kernel)

def box12112_28_gram1126 : Tree 12 := .split 2 0x81636132 2 8 (-85142843986939) box12112_28_gram1127 box12112_28_gram1130
private theorem box12112_28_gram1126_checked : box12112_28_gram1126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1125_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1126_run box12112_28_gram1126_left_eq box12112_28_gram1126_right_eq box12112_28_gram1127_checked box12112_28_gram1130_checked

private def box12112_28_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1125_right.bind (run row12112Orientation.signs 4 0x7280726370637683))).map Grid.toRows)
private def box12112_28_gram1131_run0 : Option (Grid 12) := box12112_28_gram1131_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1131_run0_eq : (box12112_28_gram1125_right.bind (run row12112Orientation.signs 4 0x7280726370637683)) = box12112_28_gram1131_run0 := by decide +kernel

private theorem box12112_28_gram1131_run : box12112_28_gram1125_right.bind (run row12112Orientation.signs 4 0x7280726370637683) = box12112_28_gram1131_run0 :=
  box12112_28_gram1131_run0_eq

private def box12112_28_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1131_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram1131_left : Option (Grid 12) := box12112_28_gram1131_leftRows.map Grid.ofRows
private theorem box12112_28_gram1131_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1131_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram1131_left := by decide +kernel

private def box12112_28_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1131_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram1131_right : Option (Grid 12) := box12112_28_gram1131_rightRows.map Grid.ofRows
private theorem box12112_28_gram1131_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1131_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram1131_right := by decide +kernel

private theorem box12112_28_gram1132_run : box12112_28_gram1131_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1131_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1131_left

private def box12112_28_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1131_left 0 0 2 3 (98486365403642) false).map Grid.toRows)
private def box12112_28_gram1132_left : Option (Grid 12) := box12112_28_gram1132_leftRows.map Grid.ofRows
private theorem box12112_28_gram1132_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1131_left 0 0 2 3 (98486365403642) false = box12112_28_gram1132_left := by decide +kernel

private def box12112_28_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1131_left 0 0 2 3 (98486365403642) true).map Grid.toRows)
private def box12112_28_gram1132_right : Option (Grid 12) := box12112_28_gram1132_rightRows.map Grid.ofRows
private theorem box12112_28_gram1132_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1131_left 0 0 2 3 (98486365403642) true = box12112_28_gram1132_right := by decide +kernel

private def box12112_28_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1132_left.bind (run row12112Orientation.signs 32 0xb241b421b480423042864086b1a5a1946483b863b563b263b0638453a982658253825182b372b172863281327132926140314321813086205320431042107283b263b163508291628652613280326032927140212130))).map Grid.toRows)
private def box12112_28_gram1133_run0 : Option (Grid 12) := box12112_28_gram1133_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1133_run0_eq : (box12112_28_gram1132_left.bind (run row12112Orientation.signs 32 0xb241b421b480423042864086b1a5a1946483b863b563b263b0638453a982658253825182b372b172863281327132926140314321813086205320431042107283b263b163508291628652613280326032927140212130)) = box12112_28_gram1133_run0 := by decide +kernel

private def box12112_28_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1133_run0.bind (run row12112Orientation.signs 11 0xb241b421b480423042864086b1a5a1946483b863b563))).map Grid.toRows)
private def box12112_28_gram1133_run32 : Option (Grid 12) := box12112_28_gram1133_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1133_run32_eq : (box12112_28_gram1133_run0.bind (run row12112Orientation.signs 11 0xb241b421b480423042864086b1a5a1946483b863b563)) = box12112_28_gram1133_run32 := by decide +kernel

private theorem box12112_28_gram1133_run : box12112_28_gram1132_left.bind (run row12112Orientation.signs 43 0xb241b421b480423042864086b1a5a1946483b863b563b263b0638453a982658253825182b372b172863281327132926140314321813086205320431042107283b263b163508291628652613280326032927140212130) = box12112_28_gram1133_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb241b421b480423042864086b1a5a1946483b863b563b263b0638453a982658253825182b372b172863281327132926140314321813086205320431042107283b263b163508291628652613280326032927140212130 box12112_28_gram1133_run0_eq (box12112_28_gram1133_run32_eq)

def box12112_28_gram1133 : Tree 12 := .close 43 0xb241b421b480423042864086b1a5a1946483b863b563b263b0638453a982658253825182b372b172863281327132926140314321813086205320431042107283b263b163508291628652613280326032927140212130
private theorem box12112_28_gram1133_checked : box12112_28_gram1133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1132_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1133_run (by decide +kernel)

private def box12112_28_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1132_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130))).map Grid.toRows)
private def box12112_28_gram1134_run0 : Option (Grid 12) := box12112_28_gram1134_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1134_run0_eq : (box12112_28_gram1132_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130)) = box12112_28_gram1134_run0 := by decide +kernel

private theorem box12112_28_gram1134_run : box12112_28_gram1132_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130) = box12112_28_gram1134_run0 :=
  box12112_28_gram1134_run0_eq

def box12112_28_gram1134 : Tree 12 := .close 9 0x619491626132643040314321431040212130
private theorem box12112_28_gram1134_checked : box12112_28_gram1134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1132_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1134_run (by decide +kernel)

def box12112_28_gram1132 : Tree 12 := .split 0 0x0 2 3 (98486365403642) box12112_28_gram1133 box12112_28_gram1134
private theorem box12112_28_gram1132_checked : box12112_28_gram1132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1131_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1132_run box12112_28_gram1132_left_eq box12112_28_gram1132_right_eq box12112_28_gram1133_checked box12112_28_gram1134_checked

private def box12112_28_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1131_right.bind (run row12112Orientation.signs 13 0x8462845242818471862174217420428572837183816386528132))).map Grid.toRows)
private def box12112_28_gram1135_run0 : Option (Grid 12) := box12112_28_gram1135_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1135_run0_eq : (box12112_28_gram1131_right.bind (run row12112Orientation.signs 13 0x8462845242818471862174217420428572837183816386528132)) = box12112_28_gram1135_run0 := by decide +kernel

private theorem box12112_28_gram1135_run : box12112_28_gram1131_right.bind (run row12112Orientation.signs 13 0x8462845242818471862174217420428572837183816386528132) = box12112_28_gram1135_run0 :=
  box12112_28_gram1135_run0_eq

def box12112_28_gram1135 : Tree 12 := .close 13 0x8462845242818471862174217420428572837183816386528132
private theorem box12112_28_gram1135_checked : box12112_28_gram1135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1131_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1135_run (by decide +kernel)

def box12112_28_gram1131 : Tree 12 := .split 4 0x7280726370637683 2 8 (-85142843986939) box12112_28_gram1132 box12112_28_gram1135
private theorem box12112_28_gram1131_checked : box12112_28_gram1131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1125_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1131_run box12112_28_gram1131_left_eq box12112_28_gram1131_right_eq box12112_28_gram1132_checked box12112_28_gram1135_checked

def box12112_28_gram1125 : Tree 12 := .split 1 0x4285 3 6 (56241106166754) box12112_28_gram1126 box12112_28_gram1131
private theorem box12112_28_gram1125_checked : box12112_28_gram1125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1113_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1125_run box12112_28_gram1125_left_eq box12112_28_gram1125_right_eq box12112_28_gram1126_checked box12112_28_gram1131_checked

def box12112_28_gram1113 : Tree 12 := .split 10 0x9163936292714251513250635162653261326032 2 8 (-96415740332584) box12112_28_gram1114 box12112_28_gram1125
private theorem box12112_28_gram1113_checked : box12112_28_gram1113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1091_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1113_run box12112_28_gram1113_left_eq box12112_28_gram1113_right_eq box12112_28_gram1114_checked box12112_28_gram1125_checked

def box12112_28_gram1091 : Tree 12 := .split 1 0x7283 3 6 (44479290965040) box12112_28_gram1092 box12112_28_gram1113
private theorem box12112_28_gram1091_checked : box12112_28_gram1091.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1090_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1091_run box12112_28_gram1091_left_eq box12112_28_gram1091_right_eq box12112_28_gram1092_checked box12112_28_gram1113_checked

private def box12112_28_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1090_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_28_gram1136_run0 : Option (Grid 12) := box12112_28_gram1136_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1136_run0_eq : (box12112_28_gram1090_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_28_gram1136_run0 := by decide +kernel

private theorem box12112_28_gram1136_run : box12112_28_gram1090_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_28_gram1136_run0 :=
  box12112_28_gram1136_run0_eq

def box12112_28_gram1136 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_28_gram1136_checked : box12112_28_gram1136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1090_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1136_run (by decide +kernel)

def box12112_28_gram1090 : Tree 12 := .split 0 0x0 2 8 (-73869947641293) box12112_28_gram1091 box12112_28_gram1136
private theorem box12112_28_gram1090_checked : box12112_28_gram1090.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1089_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1090_run box12112_28_gram1090_left_eq box12112_28_gram1090_right_eq box12112_28_gram1091_checked box12112_28_gram1136_checked

private def box12112_28_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1089_right.bind (run row12112Orientation.signs 3 0x768386736132))).map Grid.toRows)
private def box12112_28_gram1137_run0 : Option (Grid 12) := box12112_28_gram1137_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1137_run0_eq : (box12112_28_gram1089_right.bind (run row12112Orientation.signs 3 0x768386736132)) = box12112_28_gram1137_run0 := by decide +kernel

private theorem box12112_28_gram1137_run : box12112_28_gram1089_right.bind (run row12112Orientation.signs 3 0x768386736132) = box12112_28_gram1137_run0 :=
  box12112_28_gram1137_run0_eq

private def box12112_28_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1137_run0 0 0 2 8 (-73869947641293) false).map Grid.toRows)
private def box12112_28_gram1137_left : Option (Grid 12) := box12112_28_gram1137_leftRows.map Grid.ofRows
private theorem box12112_28_gram1137_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1137_run0 0 0 2 8 (-73869947641293) false = box12112_28_gram1137_left := by decide +kernel

private def box12112_28_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1137_run0 0 0 2 8 (-73869947641293) true).map Grid.toRows)
private def box12112_28_gram1137_right : Option (Grid 12) := box12112_28_gram1137_rightRows.map Grid.ofRows
private theorem box12112_28_gram1137_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1137_run0 0 0 2 8 (-73869947641293) true = box12112_28_gram1137_right := by decide +kernel

private def box12112_28_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1137_left.bind (run row12112Orientation.signs 3 0x927172836582))).map Grid.toRows)
private def box12112_28_gram1138_run0 : Option (Grid 12) := box12112_28_gram1138_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1138_run0_eq : (box12112_28_gram1137_left.bind (run row12112Orientation.signs 3 0x927172836582)) = box12112_28_gram1138_run0 := by decide +kernel

private theorem box12112_28_gram1138_run : box12112_28_gram1137_left.bind (run row12112Orientation.signs 3 0x927172836582) = box12112_28_gram1138_run0 :=
  box12112_28_gram1138_run0_eq

private def box12112_28_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1138_run0 0 0 3 6 (91526551771896) false).map Grid.toRows)
private def box12112_28_gram1138_left : Option (Grid 12) := box12112_28_gram1138_leftRows.map Grid.ofRows
private theorem box12112_28_gram1138_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1138_run0 0 0 3 6 (91526551771896) false = box12112_28_gram1138_left := by decide +kernel

private def box12112_28_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1138_run0 0 0 3 6 (91526551771896) true).map Grid.toRows)
private def box12112_28_gram1138_right : Option (Grid 12) := box12112_28_gram1138_rightRows.map Grid.ofRows
private theorem box12112_28_gram1138_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1138_run0 0 0 3 6 (91526551771896) true = box12112_28_gram1138_right := by decide +kernel

private def box12112_28_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1138_left.bind (run row12112Orientation.signs 18 0x421040314391936291629271425172635132b120512076839163b0635062653261326032))).map Grid.toRows)
private def box12112_28_gram1139_run0 : Option (Grid 12) := box12112_28_gram1139_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1139_run0_eq : (box12112_28_gram1138_left.bind (run row12112Orientation.signs 18 0x421040314391936291629271425172635132b120512076839163b0635062653261326032)) = box12112_28_gram1139_run0 := by decide +kernel

private theorem box12112_28_gram1139_run : box12112_28_gram1138_left.bind (run row12112Orientation.signs 18 0x421040314391936291629271425172635132b120512076839163b0635062653261326032) = box12112_28_gram1139_run0 :=
  box12112_28_gram1139_run0_eq

private def box12112_28_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1139_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram1139_left : Option (Grid 12) := box12112_28_gram1139_leftRows.map Grid.ofRows
private theorem box12112_28_gram1139_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1139_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram1139_left := by decide +kernel

private def box12112_28_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1139_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram1139_right : Option (Grid 12) := box12112_28_gram1139_rightRows.map Grid.ofRows
private theorem box12112_28_gram1139_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1139_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram1139_right := by decide +kernel

private def box12112_28_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1139_left.bind (run row12112Orientation.signs 5 0x42104031439193629271))).map Grid.toRows)
private def box12112_28_gram1140_run0 : Option (Grid 12) := box12112_28_gram1140_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1140_run0_eq : (box12112_28_gram1139_left.bind (run row12112Orientation.signs 5 0x42104031439193629271)) = box12112_28_gram1140_run0 := by decide +kernel

private theorem box12112_28_gram1140_run : box12112_28_gram1139_left.bind (run row12112Orientation.signs 5 0x42104031439193629271) = box12112_28_gram1140_run0 :=
  box12112_28_gram1140_run0_eq

private def box12112_28_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1140_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram1140_left : Option (Grid 12) := box12112_28_gram1140_leftRows.map Grid.ofRows
private theorem box12112_28_gram1140_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1140_run0 0 0 3 6 (79764736570182) false = box12112_28_gram1140_left := by decide +kernel

private def box12112_28_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1140_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram1140_right : Option (Grid 12) := box12112_28_gram1140_rightRows.map Grid.ofRows
private theorem box12112_28_gram1140_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1140_run0 0 0 3 6 (79764736570182) true = box12112_28_gram1140_right := by decide +kernel

private def box12112_28_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1140_left.bind (run row12112Orientation.signs 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032))).map Grid.toRows)
private def box12112_28_gram1141_run0 : Option (Grid 12) := box12112_28_gram1141_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1141_run0_eq : (box12112_28_gram1140_left.bind (run row12112Orientation.signs 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032)) = box12112_28_gram1141_run0 := by decide +kernel

private theorem box12112_28_gram1141_run : box12112_28_gram1140_left.bind (run row12112Orientation.signs 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032) = box12112_28_gram1141_run0 :=
  box12112_28_gram1141_run0_eq

def box12112_28_gram1141 : Tree 12 := .close 19 0x3061619464324261432164304230619442634031432164304230403143214391916261326032
private theorem box12112_28_gram1141_checked : box12112_28_gram1141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1140_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1141_run (by decide +kernel)

private def box12112_28_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1140_right.bind (run row12112Orientation.signs 32 0x70b6b074b07370634063764374b2b342b4326432b261426140317621742143214230b387b1a4a194619491647483b8734263b172b342a142b43240314321643042304296b26340634031432164304230b3877285b863403175214321b387b86372634391b3877683b86393626032))).map Grid.toRows)
private def box12112_28_gram1142_run0 : Option (Grid 12) := box12112_28_gram1142_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1142_run0_eq : (box12112_28_gram1140_right.bind (run row12112Orientation.signs 32 0x70b6b074b07370634063764374b2b342b4326432b261426140317621742143214230b387b1a4a194619491647483b8734263b172b342a142b43240314321643042304296b26340634031432164304230b3877285b863403175214321b387b86372634391b3877683b86393626032)) = box12112_28_gram1142_run0 := by decide +kernel

private def box12112_28_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1142_run0.bind (run row12112Orientation.signs 23 0x70b6b074b07370634063764374b2b342b4326432b261426140317621742143214230b387b1a4a194619491647483))).map Grid.toRows)
private def box12112_28_gram1142_run32 : Option (Grid 12) := box12112_28_gram1142_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1142_run32_eq : (box12112_28_gram1142_run0.bind (run row12112Orientation.signs 23 0x70b6b074b07370634063764374b2b342b4326432b261426140317621742143214230b387b1a4a194619491647483)) = box12112_28_gram1142_run32 := by decide +kernel

private theorem box12112_28_gram1142_run : box12112_28_gram1140_right.bind (run row12112Orientation.signs 55 0x70b6b074b07370634063764374b2b342b4326432b261426140317621742143214230b387b1a4a194619491647483b8734263b172b342a142b43240314321643042304296b26340634031432164304230b3877285b863403175214321b387b86372634391b3877683b86393626032) = box12112_28_gram1142_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x70b6b074b07370634063764374b2b342b4326432b261426140317621742143214230b387b1a4a194619491647483b8734263b172b342a142b43240314321643042304296b26340634031432164304230b3877285b863403175214321b387b86372634391b3877683b86393626032 box12112_28_gram1142_run0_eq (box12112_28_gram1142_run32_eq)

def box12112_28_gram1142 : Tree 12 := .close 55 0x70b6b074b07370634063764374b2b342b4326432b261426140317621742143214230b387b1a4a194619491647483b8734263b172b342a142b43240314321643042304296b26340634031432164304230b3877285b863403175214321b387b86372634391b3877683b86393626032
private theorem box12112_28_gram1142_checked : box12112_28_gram1142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1140_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1142_run (by decide +kernel)

def box12112_28_gram1140 : Tree 12 := .split 5 0x42104031439193629271 3 6 (79764736570182) box12112_28_gram1141 box12112_28_gram1142
private theorem box12112_28_gram1140_checked : box12112_28_gram1140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1139_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1140_run box12112_28_gram1140_left_eq box12112_28_gram1140_right_eq box12112_28_gram1141_checked box12112_28_gram1142_checked

private def box12112_28_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1139_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram1143_run0 : Option (Grid 12) := box12112_28_gram1143_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1143_run0_eq : (box12112_28_gram1139_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram1143_run0 := by decide +kernel

private theorem box12112_28_gram1143_run : box12112_28_gram1139_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram1143_run0 :=
  box12112_28_gram1143_run0_eq

private def box12112_28_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1143_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram1143_left : Option (Grid 12) := box12112_28_gram1143_leftRows.map Grid.ofRows
private theorem box12112_28_gram1143_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1143_run0 0 0 3 6 (79764736570182) false = box12112_28_gram1143_left := by decide +kernel

private def box12112_28_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1143_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram1143_right : Option (Grid 12) := box12112_28_gram1143_rightRows.map Grid.ofRows
private theorem box12112_28_gram1143_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1143_run0 0 0 3 6 (79764736570182) true = box12112_28_gram1143_right := by decide +kernel

private def box12112_28_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1143_left.bind (run row12112Orientation.signs 20 0x60316321619464324261432142306194426340314321643042304063403143214391916261326032))).map Grid.toRows)
private def box12112_28_gram1144_run0 : Option (Grid 12) := box12112_28_gram1144_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1144_run0_eq : (box12112_28_gram1143_left.bind (run row12112Orientation.signs 20 0x60316321619464324261432142306194426340314321643042304063403143214391916261326032)) = box12112_28_gram1144_run0 := by decide +kernel

private theorem box12112_28_gram1144_run : box12112_28_gram1143_left.bind (run row12112Orientation.signs 20 0x60316321619464324261432142306194426340314321643042304063403143214391916261326032) = box12112_28_gram1144_run0 :=
  box12112_28_gram1144_run0_eq

def box12112_28_gram1144 : Tree 12 := .close 20 0x60316321619464324261432142306194426340314321643042304063403143214391916261326032
private theorem box12112_28_gram1144_checked : box12112_28_gram1144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1143_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1144_run (by decide +kernel)

private def box12112_28_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1143_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a19461949164a142b432403143216430423042634063b1724031432164304230403143217280b26372637063439176839362))).map Grid.toRows)
private def box12112_28_gram1145_run0 : Option (Grid 12) := box12112_28_gram1145_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1145_run0_eq : (box12112_28_gram1143_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a19461949164a142b432403143216430423042634063b1724031432164304230403143217280b26372637063439176839362)) = box12112_28_gram1145_run0 := by decide +kernel

private theorem box12112_28_gram1145_run : box12112_28_gram1143_right.bind (run row12112Orientation.signs 32 0xb172b142b432b26142614230b1a4a19461949164a142b432403143216430423042634063b1724031432164304230403143217280b26372637063439176839362) = box12112_28_gram1145_run0 :=
  box12112_28_gram1145_run0_eq

def box12112_28_gram1145 : Tree 12 := .close 32 0xb172b142b432b26142614230b1a4a19461949164a142b432403143216430423042634063b1724031432164304230403143217280b26372637063439176839362
private theorem box12112_28_gram1145_checked : box12112_28_gram1145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1143_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1145_run (by decide +kernel)

def box12112_28_gram1143 : Tree 12 := .split 1 0x4285 3 6 (79764736570182) box12112_28_gram1144 box12112_28_gram1145
private theorem box12112_28_gram1143_checked : box12112_28_gram1143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1139_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1143_run box12112_28_gram1143_left_eq box12112_28_gram1143_right_eq box12112_28_gram1144_checked box12112_28_gram1145_checked

def box12112_28_gram1139 : Tree 12 := .split 18 0x421040314391936291629271425172635132b120512076839163b0635062653261326032 2 8 (-96415740332584) box12112_28_gram1140 box12112_28_gram1143
private theorem box12112_28_gram1139_checked : box12112_28_gram1139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1138_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1139_run box12112_28_gram1139_left_eq box12112_28_gram1139_right_eq box12112_28_gram1140_checked box12112_28_gram1143_checked

private def box12112_28_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1138_right.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296b8636432403143214230403143214210b263439142514031b387a194726393629162513243919271b12051207683b8637263b063506393629162653261326032))).map Grid.toRows)
private def box12112_28_gram1146_run0 : Option (Grid 12) := box12112_28_gram1146_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1146_run0_eq : (box12112_28_gram1138_right.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296b8636432403143214230403143214210b263439142514031b387a194726393629162513243919271b12051207683b8637263b063506393629162653261326032)) = box12112_28_gram1146_run0 := by decide +kernel

private def box12112_28_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1146_run0.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296))).map Grid.toRows)
private def box12112_28_gram1146_run32 : Option (Grid 12) := box12112_28_gram1146_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1146_run32_eq : (box12112_28_gram1146_run0.bind (run row12112Orientation.signs 32 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296)) = box12112_28_gram1146_run32 := by decide +kernel

private def box12112_28_gram1146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1146_run32.bind (run row12112Orientation.signs 28 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b142))).map Grid.toRows)
private def box12112_28_gram1146_run64 : Option (Grid 12) := box12112_28_gram1146_run64Rows.map Grid.ofRows
private theorem box12112_28_gram1146_run64_eq : (box12112_28_gram1146_run32.bind (run row12112Orientation.signs 28 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b142)) = box12112_28_gram1146_run64 := by decide +kernel

private theorem box12112_28_gram1146_run : box12112_28_gram1138_right.bind (run row12112Orientation.signs 92 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296b8636432403143214230403143214210b263439142514031b387a194726393629162513243919271b12051207683b8637263b063506393629162653261326032) = box12112_28_gram1146_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296b8636432403143214230403143214210b263439142514031b387a194726393629162513243919271b12051207683b8637263b063506393629162653261326032 box12112_28_gram1146_run0_eq (run_from_eq row12112Orientation.signs 32 28 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296 box12112_28_gram1146_run32_eq (box12112_28_gram1146_run64_eq))

def box12112_28_gram1146 : Tree 12 := .close 92 0x108551b45174b5835483b87384738173b563754374b271b2b1728172b362b14272b1b271b261b421b38742966194b87371b2b172b342b14264325432b261b421742143214230b3874296b1a47483b8638453b172a1426432b2614031b421432142304296b1a4b172a142b4324031432164304230b3874296b8636432403143214230403143214210b263439142514031b387a194726393629162513243919271b12051207683b8637263b063506393629162653261326032
private theorem box12112_28_gram1146_checked : box12112_28_gram1146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1138_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1146_run (by decide +kernel)

def box12112_28_gram1138 : Tree 12 := .split 3 0x927172836582 3 6 (91526551771896) box12112_28_gram1139 box12112_28_gram1146
private theorem box12112_28_gram1138_checked : box12112_28_gram1138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1137_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1138_run box12112_28_gram1138_left_eq box12112_28_gram1138_right_eq box12112_28_gram1139_checked box12112_28_gram1146_checked

private def box12112_28_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1137_right.bind (run row12112Orientation.signs 3 0x862181628132))).map Grid.toRows)
private def box12112_28_gram1147_run0 : Option (Grid 12) := box12112_28_gram1147_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1147_run0_eq : (box12112_28_gram1137_right.bind (run row12112Orientation.signs 3 0x862181628132)) = box12112_28_gram1147_run0 := by decide +kernel

private theorem box12112_28_gram1147_run : box12112_28_gram1137_right.bind (run row12112Orientation.signs 3 0x862181628132) = box12112_28_gram1147_run0 :=
  box12112_28_gram1147_run0_eq

def box12112_28_gram1147 : Tree 12 := .close 3 0x862181628132
private theorem box12112_28_gram1147_checked : box12112_28_gram1147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1137_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1147_run (by decide +kernel)

def box12112_28_gram1137 : Tree 12 := .split 3 0x768386736132 2 8 (-73869947641293) box12112_28_gram1138 box12112_28_gram1147
private theorem box12112_28_gram1137_checked : box12112_28_gram1137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1089_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1137_run box12112_28_gram1137_left_eq box12112_28_gram1137_right_eq box12112_28_gram1138_checked box12112_28_gram1147_checked

def box12112_28_gram1089 : Tree 12 := .split 17 0x21304210321021303210213032102130321021303210613021303210603272302130 3 6 (68002921368468) box12112_28_gram1090 box12112_28_gram1137
theorem box12112_28_gram1089_checked : box12112_28_gram1089.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram949_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1089_run box12112_28_gram1089_left_eq box12112_28_gram1089_right_eq box12112_28_gram1090_checked box12112_28_gram1137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
