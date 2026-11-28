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
private theorem box12112_25_gram1090_run : box12112_25_gram1068_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram1068_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram1068_right

private def box12112_25_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1068_right 0 0 2 3 (90959104990691) false).map Grid.toRows)
private def box12112_25_gram1090_left : Option (Grid 12) := box12112_25_gram1090_leftRows.map Grid.ofRows
private theorem box12112_25_gram1090_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1068_right 0 0 2 3 (90959104990691) false = box12112_25_gram1090_left := by decide +kernel

private def box12112_25_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1068_right 0 0 2 3 (90959104990691) true).map Grid.toRows)
private def box12112_25_gram1090_right : Option (Grid 12) := box12112_25_gram1090_rightRows.map Grid.ofRows
private theorem box12112_25_gram1090_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1068_right 0 0 2 3 (90959104990691) true = box12112_25_gram1090_right := by decide +kernel

private def box12112_25_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1090_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_25_gram1091_run0 : Option (Grid 12) := box12112_25_gram1091_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1091_run0_eq : (box12112_25_gram1090_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_25_gram1091_run0 := by decide +kernel

private theorem box12112_25_gram1091_run : box12112_25_gram1090_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_25_gram1091_run0 :=
  box12112_25_gram1091_run0_eq

private def box12112_25_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1091_run0 0 0 3 6 (161364014870394) false).map Grid.toRows)
private def box12112_25_gram1091_left : Option (Grid 12) := box12112_25_gram1091_leftRows.map Grid.ofRows
private theorem box12112_25_gram1091_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1091_run0 0 0 3 6 (161364014870394) false = box12112_25_gram1091_left := by decide +kernel

private def box12112_25_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1091_run0 0 0 3 6 (161364014870394) true).map Grid.toRows)
private def box12112_25_gram1091_right : Option (Grid 12) := box12112_25_gram1091_rightRows.map Grid.ofRows
private theorem box12112_25_gram1091_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1091_run0 0 0 3 6 (161364014870394) true = box12112_25_gram1091_right := by decide +kernel

private def box12112_25_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1091_left.bind (run row12112Orientation.signs 12 0xb387b873b362b387b863b263b362b3878673b863b2636130))).map Grid.toRows)
private def box12112_25_gram1092_run0 : Option (Grid 12) := box12112_25_gram1092_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1092_run0_eq : (box12112_25_gram1091_left.bind (run row12112Orientation.signs 12 0xb387b873b362b387b863b263b362b3878673b863b2636130)) = box12112_25_gram1092_run0 := by decide +kernel

private theorem box12112_25_gram1092_run : box12112_25_gram1091_left.bind (run row12112Orientation.signs 12 0xb387b873b362b387b863b263b362b3878673b863b2636130) = box12112_25_gram1092_run0 :=
  box12112_25_gram1092_run0_eq

private def box12112_25_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1092_run0 0 0 2 8 (-72498875745469) false).map Grid.toRows)
private def box12112_25_gram1092_left : Option (Grid 12) := box12112_25_gram1092_leftRows.map Grid.ofRows
private theorem box12112_25_gram1092_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1092_run0 0 0 2 8 (-72498875745469) false = box12112_25_gram1092_left := by decide +kernel

private def box12112_25_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1092_run0 0 0 2 8 (-72498875745469) true).map Grid.toRows)
private def box12112_25_gram1092_right : Option (Grid 12) := box12112_25_gram1092_rightRows.map Grid.ofRows
private theorem box12112_25_gram1092_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1092_run0 0 0 2 8 (-72498875745469) true = box12112_25_gram1092_right := by decide +kernel

private def box12112_25_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1092_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_25_gram1093_run0 : Option (Grid 12) := box12112_25_gram1093_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1093_run0_eq : (box12112_25_gram1092_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_25_gram1093_run0 := by decide +kernel

private theorem box12112_25_gram1093_run : box12112_25_gram1092_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_25_gram1093_run0 :=
  box12112_25_gram1093_run0_eq

private def box12112_25_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1093_run0 0 0 2 3 (59047044670884) false).map Grid.toRows)
private def box12112_25_gram1093_left : Option (Grid 12) := box12112_25_gram1093_leftRows.map Grid.ofRows
private theorem box12112_25_gram1093_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1093_run0 0 0 2 3 (59047044670884) false = box12112_25_gram1093_left := by decide +kernel

private def box12112_25_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1093_run0 0 0 2 3 (59047044670884) true).map Grid.toRows)
private def box12112_25_gram1093_right : Option (Grid 12) := box12112_25_gram1093_rightRows.map Grid.ofRows
private theorem box12112_25_gram1093_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1093_run0 0 0 2 3 (59047044670884) true = box12112_25_gram1093_right := by decide +kernel

private def box12112_25_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1093_left.bind (run row12112Orientation.signs 11 0x32b6b283b873b362b387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_25_gram1094_run0 : Option (Grid 12) := box12112_25_gram1094_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1094_run0_eq : (box12112_25_gram1093_left.bind (run row12112Orientation.signs 11 0x32b6b283b873b362b387b873b263b362b387b873b263)) = box12112_25_gram1094_run0 := by decide +kernel

private theorem box12112_25_gram1094_run : box12112_25_gram1093_left.bind (run row12112Orientation.signs 11 0x32b6b283b873b362b387b873b263b362b387b873b263) = box12112_25_gram1094_run0 :=
  box12112_25_gram1094_run0_eq

def box12112_25_gram1094 : Tree 12 := .close 11 0x32b6b283b873b362b387b873b263b362b387b873b263
private theorem box12112_25_gram1094_checked : box12112_25_gram1094.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1093_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1094_run (by decide +kernel)

private def box12112_25_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1093_right.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130))).map Grid.toRows)
private def box12112_25_gram1095_run0 : Option (Grid 12) := box12112_25_gram1095_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1095_run0_eq : (box12112_25_gram1093_right.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130)) = box12112_25_gram1095_run0 := by decide +kernel

private theorem box12112_25_gram1095_run : box12112_25_gram1093_right.bind (run row12112Orientation.signs 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130) = box12112_25_gram1095_run0 :=
  box12112_25_gram1095_run0_eq

private def box12112_25_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1095_run0 0 0 3 6 (137750747341271) false).map Grid.toRows)
private def box12112_25_gram1095_left : Option (Grid 12) := box12112_25_gram1095_leftRows.map Grid.ofRows
private theorem box12112_25_gram1095_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1095_run0 0 0 3 6 (137750747341271) false = box12112_25_gram1095_left := by decide +kernel

private def box12112_25_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1095_run0 0 0 3 6 (137750747341271) true).map Grid.toRows)
private def box12112_25_gram1095_right : Option (Grid 12) := box12112_25_gram1095_rightRows.map Grid.ofRows
private theorem box12112_25_gram1095_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1095_run0 0 0 3 6 (137750747341271) true = box12112_25_gram1095_right := by decide +kernel

private def box12112_25_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1095_left.bind (run row12112Orientation.signs 7 0x7563726376835162653261326032))).map Grid.toRows)
private def box12112_25_gram1096_run0 : Option (Grid 12) := box12112_25_gram1096_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1096_run0_eq : (box12112_25_gram1095_left.bind (run row12112Orientation.signs 7 0x7563726376835162653261326032)) = box12112_25_gram1096_run0 := by decide +kernel

private theorem box12112_25_gram1096_run : box12112_25_gram1095_left.bind (run row12112Orientation.signs 7 0x7563726376835162653261326032) = box12112_25_gram1096_run0 :=
  box12112_25_gram1096_run0_eq

private def box12112_25_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1096_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram1096_left : Option (Grid 12) := box12112_25_gram1096_leftRows.map Grid.ofRows
private theorem box12112_25_gram1096_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1096_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram1096_left := by decide +kernel

private def box12112_25_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1096_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram1096_right : Option (Grid 12) := box12112_25_gram1096_rightRows.map Grid.ofRows
private theorem box12112_25_gram1096_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1096_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram1096_right := by decide +kernel

private def box12112_25_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1096_left.bind (run row12112Orientation.signs 11 0xb263b372b36251868673b263b3729172b3627285b263))).map Grid.toRows)
private def box12112_25_gram1097_run0 : Option (Grid 12) := box12112_25_gram1097_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1097_run0_eq : (box12112_25_gram1096_left.bind (run row12112Orientation.signs 11 0xb263b372b36251868673b263b3729172b3627285b263)) = box12112_25_gram1097_run0 := by decide +kernel

private theorem box12112_25_gram1097_run : box12112_25_gram1096_left.bind (run row12112Orientation.signs 11 0xb263b372b36251868673b263b3729172b3627285b263) = box12112_25_gram1097_run0 :=
  box12112_25_gram1097_run0_eq

private def box12112_25_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1097_run0 0 0 2 3 (75003074830787) false).map Grid.toRows)
private def box12112_25_gram1097_left : Option (Grid 12) := box12112_25_gram1097_leftRows.map Grid.ofRows
private theorem box12112_25_gram1097_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1097_run0 0 0 2 3 (75003074830787) false = box12112_25_gram1097_left := by decide +kernel

private def box12112_25_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1097_run0 0 0 2 3 (75003074830787) true).map Grid.toRows)
private def box12112_25_gram1097_right : Option (Grid 12) := box12112_25_gram1097_rightRows.map Grid.ofRows
private theorem box12112_25_gram1097_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1097_run0 0 0 2 3 (75003074830787) true = box12112_25_gram1097_right := by decide +kernel

private def box12112_25_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1097_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362))).map Grid.toRows)
private def box12112_25_gram1098_run0 : Option (Grid 12) := box12112_25_gram1098_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1098_run0_eq : (box12112_25_gram1097_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362)) = box12112_25_gram1098_run0 := by decide +kernel

private theorem box12112_25_gram1098_run : box12112_25_gram1097_left.bind (run row12112Orientation.signs 5 0x72b37283b263b372b362) = box12112_25_gram1098_run0 :=
  box12112_25_gram1098_run0_eq

def box12112_25_gram1098 : Tree 12 := .close 5 0x72b37283b263b372b362
private theorem box12112_25_gram1098_checked : box12112_25_gram1098.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1097_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1098_run (by decide +kernel)

private def box12112_25_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1097_right.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6b263b372b3624391907142516521b9807285a1947183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130))).map Grid.toRows)
private def box12112_25_gram1099_run0 : Option (Grid 12) := box12112_25_gram1099_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1099_run0_eq : (box12112_25_gram1097_right.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6b263b372b3624391907142516521b9807285a1947183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130)) = box12112_25_gram1099_run0 := by decide +kernel

private def box12112_25_gram1099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1099_run0.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6))).map Grid.toRows)
private def box12112_25_gram1099_run32 : Option (Grid 12) := box12112_25_gram1099_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1099_run32_eq : (box12112_25_gram1099_run0.bind (run row12112Orientation.signs 32 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6)) = box12112_25_gram1099_run32 := by decide +kernel

private def box12112_25_gram1099_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1099_run32.bind (run row12112Orientation.signs 21 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453))).map Grid.toRows)
private def box12112_25_gram1099_run64 : Option (Grid 12) := box12112_25_gram1099_run64Rows.map Grid.ofRows
private theorem box12112_25_gram1099_run64_eq : (box12112_25_gram1099_run32.bind (run row12112Orientation.signs 21 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453)) = box12112_25_gram1099_run64 := by decide +kernel

private theorem box12112_25_gram1099_run : box12112_25_gram1097_right.bind (run row12112Orientation.signs 85 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6b263b372b3624391907142516521b9807285a1947183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130) = box12112_25_gram1099_run64 :=
  run_from_eq row12112Orientation.signs 32 53 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6b263b372b3624391907142516521b9807285a1947183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130 box12112_25_gram1099_run0_eq (run_from_eq row12112Orientation.signs 32 21 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6 box12112_25_gram1099_run32_eq (box12112_25_gram1099_run64_eq))

def box12112_25_gram1099 : Tree 12 := .close 85 0xb1a4a142a2b142b1b42142304296b194b17264514031b4214321b980423054ba429672b3b873b263b453b582b372b172b362b132b032645140314321423054bab563b263b372b362b432403143214230403143214210403143214210b873b263b372b3624391403193b6b263b372b3624391907142516521b9807285a1947183b8737563b2637263b06370635182b372b362936291628162b06290628062653261325132603292712130
private theorem box12112_25_gram1099_checked : box12112_25_gram1099.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1097_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1099_run (by decide +kernel)

def box12112_25_gram1097 : Tree 12 := .split 11 0xb263b372b36251868673b263b3729172b3627285b263 2 3 (75003074830787) box12112_25_gram1098 box12112_25_gram1099
private theorem box12112_25_gram1097_checked : box12112_25_gram1097.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1096_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1097_run box12112_25_gram1097_left_eq box12112_25_gram1097_right_eq box12112_25_gram1098_checked box12112_25_gram1099_checked

private def box12112_25_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1096_right.bind (run row12112Orientation.signs 8 0x72107285718321837083706381628062))).map Grid.toRows)
private def box12112_25_gram1100_run0 : Option (Grid 12) := box12112_25_gram1100_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1100_run0_eq : (box12112_25_gram1096_right.bind (run row12112Orientation.signs 8 0x72107285718321837083706381628062)) = box12112_25_gram1100_run0 := by decide +kernel

private theorem box12112_25_gram1100_run : box12112_25_gram1096_right.bind (run row12112Orientation.signs 8 0x72107285718321837083706381628062) = box12112_25_gram1100_run0 :=
  box12112_25_gram1100_run0_eq

def box12112_25_gram1100 : Tree 12 := .close 8 0x72107285718321837083706381628062
private theorem box12112_25_gram1100_checked : box12112_25_gram1100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1096_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1100_run (by decide +kernel)

def box12112_25_gram1096 : Tree 12 := .split 7 0x7563726376835162653261326032 2 8 (-95180821442664) box12112_25_gram1097 box12112_25_gram1100
private theorem box12112_25_gram1096_checked : box12112_25_gram1096.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1095_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1096_run box12112_25_gram1096_left_eq box12112_25_gram1096_right_eq box12112_25_gram1097_checked box12112_25_gram1100_checked

private def box12112_25_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1095_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062653260329271907172617621723081302130b38793b632b65386b286728576836583718390837083b873756370638653b3629362816251628062653261326032))).map Grid.toRows)
private def box12112_25_gram1101_run0 : Option (Grid 12) := box12112_25_gram1101_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1101_run0_eq : (box12112_25_gram1095_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062653260329271907172617621723081302130b38793b632b65386b286728576836583718390837083b873756370638653b3629362816251628062653261326032)) = box12112_25_gram1101_run0 := by decide +kernel

private def box12112_25_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1101_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062))).map Grid.toRows)
private def box12112_25_gram1101_run32 : Option (Grid 12) := box12112_25_gram1101_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1101_run32_eq : (box12112_25_gram1101_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062)) = box12112_25_gram1101_run32 := by decide +kernel

private def box12112_25_gram1101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1101_run32.bind (run row12112Orientation.signs 24 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b354934293))).map Grid.toRows)
private def box12112_25_gram1101_run64 : Option (Grid 12) := box12112_25_gram1101_run64Rows.map Grid.ofRows
private theorem box12112_25_gram1101_run64_eq : (box12112_25_gram1101_run32.bind (run row12112Orientation.signs 24 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b354934293)) = box12112_25_gram1101_run64 := by decide +kernel

private theorem box12112_25_gram1101_run : box12112_25_gram1095_right.bind (run row12112Orientation.signs 88 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062653260329271907172617621723081302130b38793b632b65386b286728576836583718390837083b873756370638653b3629362816251628062653261326032) = box12112_25_gram1101_run64 :=
  run_from_eq row12112Orientation.signs 32 56 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062653260329271907172617621723081302130b38793b632b65386b286728576836583718390837083b873756370638653b3629362816251628062653261326032 box12112_25_gram1101_run0_eq (run_from_eq row12112Orientation.signs 32 24 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062 box12112_25_gram1101_run32_eq (box12112_25_gram1101_run64_eq))

def box12112_25_gram1101 : Tree 12 := .close 88 0xb1545493b5839583b873b172b362b432b1325132435142514321213053b8b38793b632b6b586b286728582b3549342939583b8738673b263b362516261325132439142517621b9702130b38793b632b65386b286518672857083b973b87386737563b0636182b3629162b06290628062653260329271907172617621723081302130b38793b632b65386b286728576836583718390837083b873756370638653b3629362816251628062653261326032
private theorem box12112_25_gram1101_checked : box12112_25_gram1101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1095_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1101_run (by decide +kernel)

def box12112_25_gram1095 : Tree 12 := .split 21 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b173b263816261322130 3 6 (137750747341271) box12112_25_gram1096 box12112_25_gram1101
private theorem box12112_25_gram1095_checked : box12112_25_gram1095.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1093_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1095_run box12112_25_gram1095_left_eq box12112_25_gram1095_right_eq box12112_25_gram1096_checked box12112_25_gram1101_checked

def box12112_25_gram1093 : Tree 12 := .split 1 0x6582 2 3 (59047044670884) box12112_25_gram1094 box12112_25_gram1095
private theorem box12112_25_gram1093_checked : box12112_25_gram1093.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1092_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1093_run box12112_25_gram1093_left_eq box12112_25_gram1093_right_eq box12112_25_gram1094_checked box12112_25_gram1095_checked

private def box12112_25_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1092_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620))).map Grid.toRows)
private def box12112_25_gram1102_run0 : Option (Grid 12) := box12112_25_gram1102_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1102_run0_eq : (box12112_25_gram1092_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620)) = box12112_25_gram1102_run0 := by decide +kernel

private theorem box12112_25_gram1102_run : box12112_25_gram1092_right.bind (run row12112Orientation.signs 4 0xb387b386b8638620) = box12112_25_gram1102_run0 :=
  box12112_25_gram1102_run0_eq

def box12112_25_gram1102 : Tree 12 := .close 4 0xb387b386b8638620
private theorem box12112_25_gram1102_checked : box12112_25_gram1102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1092_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1102_run (by decide +kernel)

def box12112_25_gram1092 : Tree 12 := .split 12 0xb387b873b362b387b863b263b362b3878673b863b2636130 2 8 (-72498875745469) box12112_25_gram1093 box12112_25_gram1102
private theorem box12112_25_gram1092_checked : box12112_25_gram1092.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1091_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1092_run box12112_25_gram1092_left_eq box12112_25_gram1092_right_eq box12112_25_gram1093_checked box12112_25_gram1102_checked

private def box12112_25_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1091_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_25_gram1103_run0 : Option (Grid 12) := box12112_25_gram1103_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1103_run0_eq : (box12112_25_gram1091_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_25_gram1103_run0 := by decide +kernel

private theorem box12112_25_gram1103_run : box12112_25_gram1091_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_25_gram1103_run0 :=
  box12112_25_gram1103_run0_eq

def box12112_25_gram1103 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_25_gram1103_checked : box12112_25_gram1103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1091_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1103_run (by decide +kernel)

def box12112_25_gram1091 : Tree 12 := .split 1 0x6032 3 6 (161364014870394) box12112_25_gram1092 box12112_25_gram1103
private theorem box12112_25_gram1091_checked : box12112_25_gram1091.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1090_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1091_run box12112_25_gram1091_left_eq box12112_25_gram1091_right_eq box12112_25_gram1092_checked box12112_25_gram1103_checked

private def box12112_25_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1090_right.bind (run row12112Orientation.signs 17 0x32102130321021303210213032102130321021306120321021303210425372302130))).map Grid.toRows)
private def box12112_25_gram1104_run0 : Option (Grid 12) := box12112_25_gram1104_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1104_run0_eq : (box12112_25_gram1090_right.bind (run row12112Orientation.signs 17 0x32102130321021303210213032102130321021306120321021303210425372302130)) = box12112_25_gram1104_run0 := by decide +kernel

private theorem box12112_25_gram1104_run : box12112_25_gram1090_right.bind (run row12112Orientation.signs 17 0x32102130321021303210213032102130321021306120321021303210425372302130) = box12112_25_gram1104_run0 :=
  box12112_25_gram1104_run0_eq

private def box12112_25_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1104_run0 0 0 3 6 (161364014870394) false).map Grid.toRows)
private def box12112_25_gram1104_left : Option (Grid 12) := box12112_25_gram1104_leftRows.map Grid.ofRows
private theorem box12112_25_gram1104_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1104_run0 0 0 3 6 (161364014870394) false = box12112_25_gram1104_left := by decide +kernel

private def box12112_25_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1104_run0 0 0 3 6 (161364014870394) true).map Grid.toRows)
private def box12112_25_gram1104_right : Option (Grid 12) := box12112_25_gram1104_rightRows.map Grid.ofRows
private theorem box12112_25_gram1104_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1104_run0 0 0 3 6 (161364014870394) true = box12112_25_gram1104_right := by decide +kernel

private def box12112_25_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1104_left.bind (run row12112Orientation.signs 32 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b3624031432142104391b120b387a194b2637263b0639362916292717261762176838673b863726361326032))).map Grid.toRows)
private def box12112_25_gram1105_run0 : Option (Grid 12) := box12112_25_gram1105_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1105_run0_eq : (box12112_25_gram1104_left.bind (run row12112Orientation.signs 32 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b3624031432142104391b120b387a194b2637263b0639362916292717261762176838673b863726361326032)) = box12112_25_gram1105_run0 := by decide +kernel

private def box12112_25_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1105_run0.bind (run row12112Orientation.signs 32 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387))).map Grid.toRows)
private def box12112_25_gram1105_run32 : Option (Grid 12) := box12112_25_gram1105_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1105_run32_eq : (box12112_25_gram1105_run0.bind (run row12112Orientation.signs 32 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387)) = box12112_25_gram1105_run32 := by decide +kernel

private def box12112_25_gram1105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1105_run32.bind (run row12112Orientation.signs 32 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230))).map Grid.toRows)
private def box12112_25_gram1105_run64 : Option (Grid 12) := box12112_25_gram1105_run64Rows.map Grid.ofRows
private theorem box12112_25_gram1105_run64_eq : (box12112_25_gram1105_run32.bind (run row12112Orientation.signs 32 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230)) = box12112_25_gram1105_run64 := by decide +kernel

private def box12112_25_gram1105_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1105_run64.bind (run row12112Orientation.signs 2 0xb387b1a4))).map Grid.toRows)
private def box12112_25_gram1105_run96 : Option (Grid 12) := box12112_25_gram1105_run96Rows.map Grid.ofRows
private theorem box12112_25_gram1105_run96_eq : (box12112_25_gram1105_run64.bind (run row12112Orientation.signs 2 0xb387b1a4)) = box12112_25_gram1105_run96 := by decide +kernel

private theorem box12112_25_gram1105_run : box12112_25_gram1104_left.bind (run row12112Orientation.signs 98 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b3624031432142104391b120b387a194b2637263b0639362916292717261762176838673b863726361326032) = box12112_25_gram1105_run96 :=
  run_from_eq row12112Orientation.signs 32 66 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b3624031432142104391b120b387a194b2637263b0639362916292717261762176838673b863726361326032 box12112_25_gram1105_run0_eq (run_from_eq row12112Orientation.signs 32 34 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387 box12112_25_gram1105_run32_eq (run_from_eq row12112Orientation.signs 32 2 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230 box12112_25_gram1105_run64_eq (box12112_25_gram1105_run96_eq)))

private def box12112_25_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1105_run96 0 0 2 8 (-86942296861841) false).map Grid.toRows)
private def box12112_25_gram1105_left : Option (Grid 12) := box12112_25_gram1105_leftRows.map Grid.ofRows
private theorem box12112_25_gram1105_left_eq : splitChild? row12112Orientation.signs box12112_25_gram1105_run96 0 0 2 8 (-86942296861841) false = box12112_25_gram1105_left := by decide +kernel

private def box12112_25_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram1105_run96 0 0 2 8 (-86942296861841) true).map Grid.toRows)
private def box12112_25_gram1105_right : Option (Grid 12) := box12112_25_gram1105_rightRows.map Grid.ofRows
private theorem box12112_25_gram1105_right_eq : splitChild? row12112Orientation.signs box12112_25_gram1105_run96 0 0 2 8 (-86942296861841) true = box12112_25_gram1105_right := by decide +kernel

private def box12112_25_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1105_left.bind (run row12112Orientation.signs 32 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230))).map Grid.toRows)
private def box12112_25_gram1106_run0 : Option (Grid 12) := box12112_25_gram1106_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1106_run0_eq : (box12112_25_gram1105_left.bind (run row12112Orientation.signs 32 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230)) = box12112_25_gram1106_run0 := by decide +kernel

private def box12112_25_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1106_run0.bind (run row12112Orientation.signs 32 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142))).map Grid.toRows)
private def box12112_25_gram1106_run32 : Option (Grid 12) := box12112_25_gram1106_run32Rows.map Grid.ofRows
private theorem box12112_25_gram1106_run32_eq : (box12112_25_gram1106_run0.bind (run row12112Orientation.signs 32 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142)) = box12112_25_gram1106_run32 := by decide +kernel

private def box12112_25_gram1106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1106_run32.bind (run row12112Orientation.signs 32 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4))).map Grid.toRows)
private def box12112_25_gram1106_run64 : Option (Grid 12) := box12112_25_gram1106_run64Rows.map Grid.ofRows
private theorem box12112_25_gram1106_run64_eq : (box12112_25_gram1106_run32.bind (run row12112Orientation.signs 32 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4)) = box12112_25_gram1106_run64 := by decide +kernel

private def box12112_25_gram1106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1106_run64.bind (run row12112Orientation.signs 13 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421))).map Grid.toRows)
private def box12112_25_gram1106_run96 : Option (Grid 12) := box12112_25_gram1106_run96Rows.map Grid.ofRows
private theorem box12112_25_gram1106_run96_eq : (box12112_25_gram1106_run64.bind (run row12112Orientation.signs 13 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421)) = box12112_25_gram1106_run96 := by decide +kernel

private theorem box12112_25_gram1106_run : box12112_25_gram1105_left.bind (run row12112Orientation.signs 109 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230) = box12112_25_gram1106_run96 :=
  run_from_eq row12112Orientation.signs 32 77 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230 box12112_25_gram1106_run0_eq (run_from_eq row12112Orientation.signs 32 45 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142 box12112_25_gram1106_run32_eq (run_from_eq row12112Orientation.signs 32 13 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4 box12112_25_gram1106_run64_eq (box12112_25_gram1106_run96_eq)))

def box12112_25_gram1106 : Tree 12 := .close 109 0xb362b271b241b3874296b87371b26482b172b14272b1b261b421b3214230b3874296b87384536482b172b342b142b2614031b42143214230b3874296b1a4b8738453b172b362a142b2614031b421642143214230b3874296b1a4b873b172b362a142b2614031b421642143214230b3874296b1a4b8736482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230b3874296b1a4b87384536482b172b362b2614031b42143214230b3874296b1a4b87384536482b172b362a142b2614031b42143214230
private theorem box12112_25_gram1106_checked : box12112_25_gram1106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1105_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1106_run (by decide +kernel)

private def box12112_25_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1105_right.bind (run row12112Orientation.signs 2 0x21838162))).map Grid.toRows)
private def box12112_25_gram1107_run0 : Option (Grid 12) := box12112_25_gram1107_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1107_run0_eq : (box12112_25_gram1105_right.bind (run row12112Orientation.signs 2 0x21838162)) = box12112_25_gram1107_run0 := by decide +kernel

private theorem box12112_25_gram1107_run : box12112_25_gram1105_right.bind (run row12112Orientation.signs 2 0x21838162) = box12112_25_gram1107_run0 :=
  box12112_25_gram1107_run0_eq

def box12112_25_gram1107 : Tree 12 := .close 2 0x21838162
private theorem box12112_25_gram1107_checked : box12112_25_gram1107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1105_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1107_run (by decide +kernel)

def box12112_25_gram1105 : Tree 12 := .split 98 0xb387b1a4b8738453b172b362a1424031b42143214230b261403143214230b1a4b172a142b432b261403143214230b387b1a4b873b172b362a142b432b261403143214230b387b1a4b873b172b362a142b432b2614251403143214230b387b1a4b873b362a142b432b1325132403143214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b263b3624031432142104391b120b387a194b2637263b0639362916292717261762176838673b863726361326032 2 8 (-86942296861841) box12112_25_gram1106 box12112_25_gram1107
private theorem box12112_25_gram1105_checked : box12112_25_gram1105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1104_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1105_run box12112_25_gram1105_left_eq box12112_25_gram1105_right_eq box12112_25_gram1106_checked box12112_25_gram1107_checked

private def box12112_25_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1104_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_25_gram1108_run0 : Option (Grid 12) := box12112_25_gram1108_run0Rows.map Grid.ofRows
private theorem box12112_25_gram1108_run0_eq : (box12112_25_gram1104_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_25_gram1108_run0 := by decide +kernel

private theorem box12112_25_gram1108_run : box12112_25_gram1104_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_25_gram1108_run0 :=
  box12112_25_gram1108_run0_eq

def box12112_25_gram1108 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_25_gram1108_checked : box12112_25_gram1108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1104_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram1108_run (by decide +kernel)

def box12112_25_gram1104 : Tree 12 := .split 17 0x32102130321021303210213032102130321021306120321021303210425372302130 3 6 (161364014870394) box12112_25_gram1105 box12112_25_gram1108
private theorem box12112_25_gram1104_checked : box12112_25_gram1104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1090_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1104_run box12112_25_gram1104_left_eq box12112_25_gram1104_right_eq box12112_25_gram1105_checked box12112_25_gram1108_checked

def box12112_25_gram1090 : Tree 12 := .split 0 0x0 2 3 (90959104990691) box12112_25_gram1091 box12112_25_gram1104
theorem box12112_25_gram1090_checked : box12112_25_gram1090.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1068_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram1090_run box12112_25_gram1090_left_eq box12112_25_gram1090_right_eq box12112_25_gram1091_checked box12112_25_gram1104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
