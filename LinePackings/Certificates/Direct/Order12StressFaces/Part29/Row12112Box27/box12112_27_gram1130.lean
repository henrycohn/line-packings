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
private theorem box12112_27_gram1130_run : box12112_27_gram1108_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1108_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1108_right

private def box12112_27_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1108_right 0 0 2 3 (91781040781771) false).map Grid.toRows)
private def box12112_27_gram1130_left : Option (Grid 12) := box12112_27_gram1130_leftRows.map Grid.ofRows
private theorem box12112_27_gram1130_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1108_right 0 0 2 3 (91781040781771) false = box12112_27_gram1130_left := by decide +kernel

private def box12112_27_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1108_right 0 0 2 3 (91781040781771) true).map Grid.toRows)
private def box12112_27_gram1130_right : Option (Grid 12) := box12112_27_gram1130_rightRows.map Grid.ofRows
private theorem box12112_27_gram1130_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1108_right 0 0 2 3 (91781040781771) true = box12112_27_gram1130_right := by decide +kernel

private def box12112_27_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1130_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_27_gram1131_run0 : Option (Grid 12) := box12112_27_gram1131_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1131_run0_eq : (box12112_27_gram1130_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_27_gram1131_run0 := by decide +kernel

private theorem box12112_27_gram1131_run : box12112_27_gram1130_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_27_gram1131_run0 :=
  box12112_27_gram1131_run0_eq

private def box12112_27_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1131_run0 0 0 3 6 (161852697455138) false).map Grid.toRows)
private def box12112_27_gram1131_left : Option (Grid 12) := box12112_27_gram1131_leftRows.map Grid.ofRows
private theorem box12112_27_gram1131_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1131_run0 0 0 3 6 (161852697455138) false = box12112_27_gram1131_left := by decide +kernel

private def box12112_27_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1131_run0 0 0 3 6 (161852697455138) true).map Grid.toRows)
private def box12112_27_gram1131_right : Option (Grid 12) := box12112_27_gram1131_rightRows.map Grid.ofRows
private theorem box12112_27_gram1131_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1131_run0 0 0 3 6 (161852697455138) true = box12112_27_gram1131_right := by decide +kernel

private def box12112_27_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1131_left.bind (run row12112Orientation.signs 4 0x7063768386736130))).map Grid.toRows)
private def box12112_27_gram1132_run0 : Option (Grid 12) := box12112_27_gram1132_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1132_run0_eq : (box12112_27_gram1131_left.bind (run row12112Orientation.signs 4 0x7063768386736130)) = box12112_27_gram1132_run0 := by decide +kernel

private theorem box12112_27_gram1132_run : box12112_27_gram1131_left.bind (run row12112Orientation.signs 4 0x7063768386736130) = box12112_27_gram1132_run0 :=
  box12112_27_gram1132_run0_eq

private def box12112_27_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1132_run0 0 0 2 8 (-73412560012547) false).map Grid.toRows)
private def box12112_27_gram1132_left : Option (Grid 12) := box12112_27_gram1132_leftRows.map Grid.ofRows
private theorem box12112_27_gram1132_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1132_run0 0 0 2 8 (-73412560012547) false = box12112_27_gram1132_left := by decide +kernel

private def box12112_27_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1132_run0 0 0 2 8 (-73412560012547) true).map Grid.toRows)
private def box12112_27_gram1132_right : Option (Grid 12) := box12112_27_gram1132_rightRows.map Grid.ofRows
private theorem box12112_27_gram1132_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1132_run0 0 0 2 8 (-73412560012547) true = box12112_27_gram1132_right := by decide +kernel

private def box12112_27_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1132_left.bind (run row12112Orientation.signs 2 0xb2636582))).map Grid.toRows)
private def box12112_27_gram1133_run0 : Option (Grid 12) := box12112_27_gram1133_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1133_run0_eq : (box12112_27_gram1132_left.bind (run row12112Orientation.signs 2 0xb2636582)) = box12112_27_gram1133_run0 := by decide +kernel

private theorem box12112_27_gram1133_run : box12112_27_gram1132_left.bind (run row12112Orientation.signs 2 0xb2636582) = box12112_27_gram1133_run0 :=
  box12112_27_gram1133_run0_eq

private def box12112_27_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1133_run0 0 0 2 3 (60005562759987) false).map Grid.toRows)
private def box12112_27_gram1133_left : Option (Grid 12) := box12112_27_gram1133_leftRows.map Grid.ofRows
private theorem box12112_27_gram1133_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1133_run0 0 0 2 3 (60005562759987) false = box12112_27_gram1133_left := by decide +kernel

private def box12112_27_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1133_run0 0 0 2 3 (60005562759987) true).map Grid.toRows)
private def box12112_27_gram1133_right : Option (Grid 12) := box12112_27_gram1133_rightRows.map Grid.ofRows
private theorem box12112_27_gram1133_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1133_run0 0 0 2 3 (60005562759987) true = box12112_27_gram1133_right := by decide +kernel

private def box12112_27_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1133_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_27_gram1134_run0 : Option (Grid 12) := box12112_27_gram1134_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1134_run0_eq : (box12112_27_gram1133_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362)) = box12112_27_gram1134_run0 := by decide +kernel

private theorem box12112_27_gram1134_run : box12112_27_gram1133_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362) = box12112_27_gram1134_run0 :=
  box12112_27_gram1134_run0_eq

def box12112_27_gram1134 : Tree 12 := .close 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362
private theorem box12112_27_gram1134_checked : box12112_27_gram1134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1133_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1134_run (by decide +kernel)

private def box12112_27_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1133_right.bind (run row12112Orientation.signs 24 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b263b362b387b873b263b362816261322130))).map Grid.toRows)
private def box12112_27_gram1135_run0 : Option (Grid 12) := box12112_27_gram1135_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1135_run0_eq : (box12112_27_gram1133_right.bind (run row12112Orientation.signs 24 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b263b362b387b873b263b362816261322130)) = box12112_27_gram1135_run0 := by decide +kernel

private theorem box12112_27_gram1135_run : box12112_27_gram1133_right.bind (run row12112Orientation.signs 24 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b263b362b387b873b263b362816261322130) = box12112_27_gram1135_run0 :=
  box12112_27_gram1135_run0_eq

private def box12112_27_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1135_run0 0 0 3 6 (138299053264921) false).map Grid.toRows)
private def box12112_27_gram1135_left : Option (Grid 12) := box12112_27_gram1135_leftRows.map Grid.ofRows
private theorem box12112_27_gram1135_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1135_run0 0 0 3 6 (138299053264921) false = box12112_27_gram1135_left := by decide +kernel

private def box12112_27_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1135_run0 0 0 3 6 (138299053264921) true).map Grid.toRows)
private def box12112_27_gram1135_right : Option (Grid 12) := box12112_27_gram1135_rightRows.map Grid.ofRows
private theorem box12112_27_gram1135_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1135_run0 0 0 3 6 (138299053264921) true = box12112_27_gram1135_right := by decide +kernel

private def box12112_27_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1135_left.bind (run row12112Orientation.signs 8 0x75637263768386535162653261326032))).map Grid.toRows)
private def box12112_27_gram1136_run0 : Option (Grid 12) := box12112_27_gram1136_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1136_run0_eq : (box12112_27_gram1135_left.bind (run row12112Orientation.signs 8 0x75637263768386535162653261326032)) = box12112_27_gram1136_run0 := by decide +kernel

private theorem box12112_27_gram1136_run : box12112_27_gram1135_left.bind (run row12112Orientation.signs 8 0x75637263768386535162653261326032) = box12112_27_gram1136_run0 :=
  box12112_27_gram1136_run0_eq

private def box12112_27_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1136_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram1136_left : Option (Grid 12) := box12112_27_gram1136_leftRows.map Grid.ofRows
private theorem box12112_27_gram1136_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1136_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram1136_left := by decide +kernel

private def box12112_27_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1136_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram1136_right : Option (Grid 12) := box12112_27_gram1136_rightRows.map Grid.ofRows
private theorem box12112_27_gram1136_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1136_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram1136_right := by decide +kernel

private def box12112_27_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1136_left.bind (run row12112Orientation.signs 25 0xb263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3875186b873b263b3627285b263))).map Grid.toRows)
private def box12112_27_gram1137_run0 : Option (Grid 12) := box12112_27_gram1137_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1137_run0_eq : (box12112_27_gram1136_left.bind (run row12112Orientation.signs 25 0xb263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3875186b873b263b3627285b263)) = box12112_27_gram1137_run0 := by decide +kernel

private theorem box12112_27_gram1137_run : box12112_27_gram1136_left.bind (run row12112Orientation.signs 25 0xb263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3875186b873b263b3627285b263) = box12112_27_gram1137_run0 :=
  box12112_27_gram1137_run0_eq

private def box12112_27_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1137_run0 0 0 2 3 (75893301770879) false).map Grid.toRows)
private def box12112_27_gram1137_left : Option (Grid 12) := box12112_27_gram1137_leftRows.map Grid.ofRows
private theorem box12112_27_gram1137_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1137_run0 0 0 2 3 (75893301770879) false = box12112_27_gram1137_left := by decide +kernel

private def box12112_27_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1137_run0 0 0 2 3 (75893301770879) true).map Grid.toRows)
private def box12112_27_gram1137_right : Option (Grid 12) := box12112_27_gram1137_rightRows.map Grid.ofRows
private theorem box12112_27_gram1137_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1137_run0 0 0 2 3 (75893301770879) true = box12112_27_gram1137_right := by decide +kernel

private def box12112_27_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1137_left.bind (run row12112Orientation.signs 6 0x328772b37283b263b372b362))).map Grid.toRows)
private def box12112_27_gram1138_run0 : Option (Grid 12) := box12112_27_gram1138_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1138_run0_eq : (box12112_27_gram1137_left.bind (run row12112Orientation.signs 6 0x328772b37283b263b372b362)) = box12112_27_gram1138_run0 := by decide +kernel

private theorem box12112_27_gram1138_run : box12112_27_gram1137_left.bind (run row12112Orientation.signs 6 0x328772b37283b263b372b362) = box12112_27_gram1138_run0 :=
  box12112_27_gram1138_run0_eq

def box12112_27_gram1138 : Tree 12 := .close 6 0x328772b37283b263b372b362
private theorem box12112_27_gram1138_checked : box12112_27_gram1138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1137_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1138_run (by decide +kernel)

private def box12112_27_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1137_right.bind (run row12112Orientation.signs 32 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b36243914031b263b372b362936243919271907165217285a19471837563b2637263706342535182b362936291628162b06290628062653261325132603292712130))).map Grid.toRows)
private def box12112_27_gram1139_run0 : Option (Grid 12) := box12112_27_gram1139_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1139_run0_eq : (box12112_27_gram1137_right.bind (run row12112Orientation.signs 32 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b36243914031b263b372b362936243919271907165217285a19471837563b2637263706342535182b362936291628162b06290628062653261325132603292712130)) = box12112_27_gram1139_run0 := by decide +kernel

private def box12112_27_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1139_run0.bind (run row12112Orientation.signs 32 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b362))).map Grid.toRows)
private def box12112_27_gram1139_run32 : Option (Grid 12) := box12112_27_gram1139_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1139_run32_eq : (box12112_27_gram1139_run0.bind (run row12112Orientation.signs 32 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b362)) = box12112_27_gram1139_run32 := by decide +kernel

private def box12112_27_gram1139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1139_run32.bind (run row12112Orientation.signs 32 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b4324031))).map Grid.toRows)
private def box12112_27_gram1139_run64 : Option (Grid 12) := box12112_27_gram1139_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1139_run64_eq : (box12112_27_gram1139_run32.bind (run row12112Orientation.signs 32 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b4324031)) = box12112_27_gram1139_run64 := by decide +kernel

private def box12112_27_gram1139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1139_run64.bind (run row12112Orientation.signs 7 0x54ba4296b19464514031b4214321))).map Grid.toRows)
private def box12112_27_gram1139_run96 : Option (Grid 12) := box12112_27_gram1139_run96Rows.map Grid.ofRows
private theorem box12112_27_gram1139_run96_eq : (box12112_27_gram1139_run64.bind (run row12112Orientation.signs 7 0x54ba4296b19464514031b4214321)) = box12112_27_gram1139_run96 := by decide +kernel

private theorem box12112_27_gram1139_run : box12112_27_gram1137_right.bind (run row12112Orientation.signs 103 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b36243914031b263b372b362936243919271907165217285a19471837563b2637263706342535182b362936291628162b06290628062653261325132603292712130) = box12112_27_gram1139_run96 :=
  run_from_eq row12112Orientation.signs 32 71 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b36243914031b263b372b362936243919271907165217285a19471837563b2637263706342535182b362936291628162b06290628062653261325132603292712130 box12112_27_gram1139_run0_eq (run_from_eq row12112Orientation.signs 32 39 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b362 box12112_27_gram1139_run32_eq (run_from_eq row12112Orientation.signs 32 7 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b4324031 box12112_27_gram1139_run64_eq (box12112_27_gram1139_run96_eq)))

private def box12112_27_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1139_run96 0 0 3 6 (126522231169812) false).map Grid.toRows)
private def box12112_27_gram1139_left : Option (Grid 12) := box12112_27_gram1139_leftRows.map Grid.ofRows
private theorem box12112_27_gram1139_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1139_run96 0 0 3 6 (126522231169812) false = box12112_27_gram1139_left := by decide +kernel

private def box12112_27_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1139_run96 0 0 3 6 (126522231169812) true).map Grid.toRows)
private def box12112_27_gram1139_right : Option (Grid 12) := box12112_27_gram1139_rightRows.map Grid.ofRows
private theorem box12112_27_gram1139_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1139_run96 0 0 3 6 (126522231169812) true = box12112_27_gram1139_right := by decide +kernel

private def box12112_27_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1139_left.bind (run row12112Orientation.signs 32 0xb154b583b48354835183b87384738173b54374b243b271b2b372b1728452b14272b142b1b241b4217421b321432142965386b1a4a194a95495838673b263b1729162a142763264326132a2b142b1b42143214230))).map Grid.toRows)
private def box12112_27_gram1140_run0 : Option (Grid 12) := box12112_27_gram1140_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1140_run0_eq : (box12112_27_gram1139_left.bind (run row12112Orientation.signs 32 0xb154b583b48354835183b87384738173b54374b243b271b2b372b1728452b14272b142b1b241b4217421b321432142965386b1a4a194a95495838673b263b1729162a142763264326132a2b142b1b42143214230)) = box12112_27_gram1140_run0 := by decide +kernel

private def box12112_27_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1140_run0.bind (run row12112Orientation.signs 10 0xb154b583b48354835183b87384738173b54374b2))).map Grid.toRows)
private def box12112_27_gram1140_run32 : Option (Grid 12) := box12112_27_gram1140_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1140_run32_eq : (box12112_27_gram1140_run0.bind (run row12112Orientation.signs 10 0xb154b583b48354835183b87384738173b54374b2)) = box12112_27_gram1140_run32 := by decide +kernel

private theorem box12112_27_gram1140_run : box12112_27_gram1139_left.bind (run row12112Orientation.signs 42 0xb154b583b48354835183b87384738173b54374b243b271b2b372b1728452b14272b142b1b241b4217421b321432142965386b1a4a194a95495838673b263b1729162a142763264326132a2b142b1b42143214230) = box12112_27_gram1140_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb154b583b48354835183b87384738173b54374b243b271b2b372b1728452b14272b142b1b241b4217421b321432142965386b1a4a194a95495838673b263b1729162a142763264326132a2b142b1b42143214230 box12112_27_gram1140_run0_eq (box12112_27_gram1140_run32_eq)

def box12112_27_gram1140 : Tree 12 := .close 42 0xb154b583b48354835183b87384738173b54374b243b271b2b372b1728452b14272b142b1b241b4217421b321432142965386b1a4a194a95495838673b263b1729162a142763264326132a2b142b1b42143214230
private theorem box12112_27_gram1140_checked : box12112_27_gram1140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1139_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1140_run (by decide +kernel)

private def box12112_27_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1139_right.bind (run row12112Orientation.signs 22 0xb15454b3b5835183b8738173b54371b2b372b172b362b14242b1b421432154ba4296b263b36264514251b541))).map Grid.toRows)
private def box12112_27_gram1141_run0 : Option (Grid 12) := box12112_27_gram1141_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1141_run0_eq : (box12112_27_gram1139_right.bind (run row12112Orientation.signs 22 0xb15454b3b5835183b8738173b54371b2b372b172b362b14242b1b421432154ba4296b263b36264514251b541)) = box12112_27_gram1141_run0 := by decide +kernel

private theorem box12112_27_gram1141_run : box12112_27_gram1139_right.bind (run row12112Orientation.signs 22 0xb15454b3b5835183b8738173b54371b2b372b172b362b14242b1b421432154ba4296b263b36264514251b541) = box12112_27_gram1141_run0 :=
  box12112_27_gram1141_run0_eq

def box12112_27_gram1141 : Tree 12 := .close 22 0xb15454b3b5835183b8738173b54371b2b372b172b362b14242b1b421432154ba4296b263b36264514251b541
private theorem box12112_27_gram1141_checked : box12112_27_gram1141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1139_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1141_run (by decide +kernel)

def box12112_27_gram1139 : Tree 12 := .split 103 0x54ba4296b19464514031b4214321b980423054ba4296b263b432b132b032645140314321423054ba4296b172b362b432645140314321423054ba4296b432645140314321423054bab372b432403143214230b873b563b263b372b362403143214230b263b372b362403143214230b263b063b372b362403143214210b263b372b362403143214210b263b372b36243914031b263b372b362936243919271907165217285a19471837563b2637263706342535182b362936291628162b06290628062653261325132603292712130 3 6 (126522231169812) box12112_27_gram1140 box12112_27_gram1141
private theorem box12112_27_gram1139_checked : box12112_27_gram1139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1137_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1139_run box12112_27_gram1139_left_eq box12112_27_gram1139_right_eq box12112_27_gram1140_checked box12112_27_gram1141_checked

def box12112_27_gram1137 : Tree 12 := .split 25 0xb263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b3875186b873b263b3627285b263 2 3 (75893301770879) box12112_27_gram1138 box12112_27_gram1139
private theorem box12112_27_gram1137_checked : box12112_27_gram1137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1136_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1137_run box12112_27_gram1137_left_eq box12112_27_gram1137_right_eq box12112_27_gram1138_checked box12112_27_gram1139_checked

private def box12112_27_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1136_right.bind (run row12112Orientation.signs 5 0x63203210218360828162))).map Grid.toRows)
private def box12112_27_gram1142_run0 : Option (Grid 12) := box12112_27_gram1142_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1142_run0_eq : (box12112_27_gram1136_right.bind (run row12112Orientation.signs 5 0x63203210218360828162)) = box12112_27_gram1142_run0 := by decide +kernel

private theorem box12112_27_gram1142_run : box12112_27_gram1136_right.bind (run row12112Orientation.signs 5 0x63203210218360828162) = box12112_27_gram1142_run0 :=
  box12112_27_gram1142_run0_eq

def box12112_27_gram1142 : Tree 12 := .close 5 0x63203210218360828162
private theorem box12112_27_gram1142_checked : box12112_27_gram1142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1136_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1142_run (by decide +kernel)

def box12112_27_gram1136 : Tree 12 := .split 8 0x75637263768386535162653261326032 2 8 (-96003797649718) box12112_27_gram1137 box12112_27_gram1142
private theorem box12112_27_gram1136_checked : box12112_27_gram1136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1135_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1136_run box12112_27_gram1136_left_eq box12112_27_gram1136_right_eq box12112_27_gram1137_checked box12112_27_gram1142_checked

private def box12112_27_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1135_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b36265326132726176212130b38732b6b286728576836583b873867375637263b362516265326132))).map Grid.toRows)
private def box12112_27_gram1143_run0 : Option (Grid 12) := box12112_27_gram1143_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1143_run0_eq : (box12112_27_gram1135_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b36265326132726176212130b38732b6b286728576836583b873867375637263b362516265326132)) = box12112_27_gram1143_run0 := by decide +kernel

private def box12112_27_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1143_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b3625162635265326132513243917621))).map Grid.toRows)
private def box12112_27_gram1143_run32 : Option (Grid 12) := box12112_27_gram1143_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1143_run32_eq : (box12112_27_gram1143_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b3625162635265326132513243917621)) = box12112_27_gram1143_run32 := by decide +kernel

private def box12112_27_gram1143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1143_run32.bind (run row12112Orientation.signs 13 0xb1545493b5839583b873b563b172b362536251626352b432b132))).map Grid.toRows)
private def box12112_27_gram1143_run64 : Option (Grid 12) := box12112_27_gram1143_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1143_run64_eq : (box12112_27_gram1143_run32.bind (run row12112Orientation.signs 13 0xb1545493b5839583b873b563b172b362536251626352b432b132)) = box12112_27_gram1143_run64 := by decide +kernel

private theorem box12112_27_gram1143_run : box12112_27_gram1135_right.bind (run row12112Orientation.signs 77 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b36265326132726176212130b38732b6b286728576836583b873867375637263b362516265326132) = box12112_27_gram1143_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b36265326132726176212130b38732b6b286728576836583b873867375637263b362516265326132 box12112_27_gram1143_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b3625162635265326132513243917621 box12112_27_gram1143_run32_eq (box12112_27_gram1143_run64_eq))

def box12112_27_gram1143 : Tree 12 := .close 77 0xb1545493b5839583b873b563b172b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b36265326132726176212130b38732b6b286728576836583b873867375637263b362516265326132
private theorem box12112_27_gram1143_checked : box12112_27_gram1143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1135_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1143_run (by decide +kernel)

def box12112_27_gram1135 : Tree 12 := .split 24 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b173b263b362b387b873b263b362816261322130 3 6 (138299053264921) box12112_27_gram1136 box12112_27_gram1143
private theorem box12112_27_gram1135_checked : box12112_27_gram1135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1133_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1135_run box12112_27_gram1135_left_eq box12112_27_gram1135_right_eq box12112_27_gram1136_checked box12112_27_gram1143_checked

def box12112_27_gram1133 : Tree 12 := .split 2 0xb2636582 2 3 (60005562759987) box12112_27_gram1134 box12112_27_gram1135
private theorem box12112_27_gram1133_checked : box12112_27_gram1133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1132_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1133_run box12112_27_gram1133_left_eq box12112_27_gram1133_right_eq box12112_27_gram1134_checked box12112_27_gram1135_checked

private def box12112_27_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1132_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620))).map Grid.toRows)
private def box12112_27_gram1144_run0 : Option (Grid 12) := box12112_27_gram1144_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1144_run0_eq : (box12112_27_gram1132_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620)) = box12112_27_gram1144_run0 := by decide +kernel

private theorem box12112_27_gram1144_run : box12112_27_gram1132_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620) = box12112_27_gram1144_run0 :=
  box12112_27_gram1144_run0_eq

def box12112_27_gram1144 : Tree 12 := .close 7 0x80b7b0867083b863608280628620
private theorem box12112_27_gram1144_checked : box12112_27_gram1144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1132_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1144_run (by decide +kernel)

def box12112_27_gram1132 : Tree 12 := .split 4 0x7063768386736130 2 8 (-73412560012547) box12112_27_gram1133 box12112_27_gram1144
private theorem box12112_27_gram1132_checked : box12112_27_gram1132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1131_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1132_run box12112_27_gram1132_left_eq box12112_27_gram1132_right_eq box12112_27_gram1133_checked box12112_27_gram1144_checked

private def box12112_27_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1131_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_27_gram1145_run0 : Option (Grid 12) := box12112_27_gram1145_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1145_run0_eq : (box12112_27_gram1131_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_27_gram1145_run0 := by decide +kernel

private theorem box12112_27_gram1145_run : box12112_27_gram1131_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_27_gram1145_run0 :=
  box12112_27_gram1145_run0_eq

def box12112_27_gram1145 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_27_gram1145_checked : box12112_27_gram1145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1131_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1145_run (by decide +kernel)

def box12112_27_gram1131 : Tree 12 := .split 1 0x6032 3 6 (161852697455138) box12112_27_gram1132 box12112_27_gram1145
private theorem box12112_27_gram1131_checked : box12112_27_gram1131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1130_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1131_run box12112_27_gram1131_left_eq box12112_27_gram1131_right_eq box12112_27_gram1132_checked box12112_27_gram1145_checked

private def box12112_27_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1130_right.bind (run row12112Orientation.signs 23 0xb387b8733210b3868673762121304210321061322130321072837632213061203210728321303210425372302130))).map Grid.toRows)
private def box12112_27_gram1146_run0 : Option (Grid 12) := box12112_27_gram1146_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1146_run0_eq : (box12112_27_gram1130_right.bind (run row12112Orientation.signs 23 0xb387b8733210b3868673762121304210321061322130321072837632213061203210728321303210425372302130)) = box12112_27_gram1146_run0 := by decide +kernel

private theorem box12112_27_gram1146_run : box12112_27_gram1130_right.bind (run row12112Orientation.signs 23 0xb387b8733210b3868673762121304210321061322130321072837632213061203210728321303210425372302130) = box12112_27_gram1146_run0 :=
  box12112_27_gram1146_run0_eq

private def box12112_27_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1146_run0 0 0 3 6 (161852697455138) false).map Grid.toRows)
private def box12112_27_gram1146_left : Option (Grid 12) := box12112_27_gram1146_leftRows.map Grid.ofRows
private theorem box12112_27_gram1146_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1146_run0 0 0 3 6 (161852697455138) false = box12112_27_gram1146_left := by decide +kernel

private def box12112_27_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1146_run0 0 0 3 6 (161852697455138) true).map Grid.toRows)
private def box12112_27_gram1146_right : Option (Grid 12) := box12112_27_gram1146_rightRows.map Grid.ofRows
private theorem box12112_27_gram1146_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1146_run0 0 0 3 6 (161852697455138) true = box12112_27_gram1146_right := by decide +kernel

private def box12112_27_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1146_left.bind (run row12112Orientation.signs 32 0x845340314321b1324251b432513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b26340314321b3624391b120b387a194b863b2637263b06393629162927172617683726361326032))).map Grid.toRows)
private def box12112_27_gram1147_run0 : Option (Grid 12) := box12112_27_gram1147_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1147_run0_eq : (box12112_27_gram1146_left.bind (run row12112Orientation.signs 32 0x845340314321b1324251b432513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b26340314321b3624391b120b387a194b863b2637263b06393629162927172617683726361326032)) = box12112_27_gram1147_run0 := by decide +kernel

private def box12112_27_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1147_run0.bind (run row12112Orientation.signs 15 0x845340314321b1324251b432513243214230b387b873b263b36251424031))).map Grid.toRows)
private def box12112_27_gram1147_run32 : Option (Grid 12) := box12112_27_gram1147_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1147_run32_eq : (box12112_27_gram1147_run0.bind (run row12112Orientation.signs 15 0x845340314321b1324251b432513243214230b387b873b263b36251424031)) = box12112_27_gram1147_run32 := by decide +kernel

private theorem box12112_27_gram1147_run : box12112_27_gram1146_left.bind (run row12112Orientation.signs 47 0x845340314321b1324251b432513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b26340314321b3624391b120b387a194b863b2637263b06393629162927172617683726361326032) = box12112_27_gram1147_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x845340314321b1324251b432513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b26340314321b3624391b120b387a194b863b2637263b06393629162927172617683726361326032 box12112_27_gram1147_run0_eq (box12112_27_gram1147_run32_eq)

private def box12112_27_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1147_run32 0 0 2 8 (-86462469956180) false).map Grid.toRows)
private def box12112_27_gram1147_left : Option (Grid 12) := box12112_27_gram1147_leftRows.map Grid.ofRows
private theorem box12112_27_gram1147_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1147_run32 0 0 2 8 (-86462469956180) false = box12112_27_gram1147_left := by decide +kernel

private def box12112_27_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1147_run32 0 0 2 8 (-86462469956180) true).map Grid.toRows)
private def box12112_27_gram1147_right : Option (Grid 12) := box12112_27_gram1147_rightRows.map Grid.ofRows
private theorem box12112_27_gram1147_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1147_run32 0 0 2 8 (-86462469956180) true = box12112_27_gram1147_right := by decide +kernel

private def box12112_27_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1147_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b261403143214230429684536482b172b2614031432142304296b1a484536482a142403143214230429684536482403143214230429684536482403143214230429684536482403143214230))).map Grid.toRows)
private def box12112_27_gram1148_run0 : Option (Grid 12) := box12112_27_gram1148_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1148_run0_eq : (box12112_27_gram1147_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b261403143214230429684536482b172b2614031432142304296b1a484536482a142403143214230429684536482403143214230429684536482403143214230429684536482403143214230)) = box12112_27_gram1148_run0 := by decide +kernel

private def box12112_27_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1148_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b26140314321423042968453))).map Grid.toRows)
private def box12112_27_gram1148_run32 : Option (Grid 12) := box12112_27_gram1148_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1148_run32_eq : (box12112_27_gram1148_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b26140314321423042968453)) = box12112_27_gram1148_run32 := by decide +kernel

private def box12112_27_gram1148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1148_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031))).map Grid.toRows)
private def box12112_27_gram1148_run64 : Option (Grid 12) := box12112_27_gram1148_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1148_run64_eq : (box12112_27_gram1148_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031)) = box12112_27_gram1148_run64 := by decide +kernel

private def box12112_27_gram1148_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1148_run64.bind (run row12112Orientation.signs 29 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031))).map Grid.toRows)
private def box12112_27_gram1148_run96 : Option (Grid 12) := box12112_27_gram1148_run96Rows.map Grid.ofRows
private theorem box12112_27_gram1148_run96_eq : (box12112_27_gram1148_run64.bind (run row12112Orientation.signs 29 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031)) = box12112_27_gram1148_run96 := by decide +kernel

private theorem box12112_27_gram1148_run : box12112_27_gram1147_left.bind (run row12112Orientation.signs 125 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b261403143214230429684536482b172b2614031432142304296b1a484536482a142403143214230429684536482403143214230429684536482403143214230429684536482403143214230) = box12112_27_gram1148_run96 :=
  run_from_eq row12112Orientation.signs 32 93 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b261403143214230429684536482b172b2614031432142304296b1a484536482a142403143214230429684536482403143214230429684536482403143214230429684536482403143214230 box12112_27_gram1148_run0_eq (run_from_eq row12112Orientation.signs 32 61 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b26140314321423042968453 box12112_27_gram1148_run32_eq (run_from_eq row12112Orientation.signs 32 29 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031 box12112_27_gram1148_run64_eq (box12112_27_gram1148_run96_eq)))

private def box12112_27_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1148_run96 0 0 3 6 (138299053264921) false).map Grid.toRows)
private def box12112_27_gram1148_left : Option (Grid 12) := box12112_27_gram1148_leftRows.map Grid.ofRows
private theorem box12112_27_gram1148_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1148_run96 0 0 3 6 (138299053264921) false = box12112_27_gram1148_left := by decide +kernel

private def box12112_27_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1148_run96 0 0 3 6 (138299053264921) true).map Grid.toRows)
private def box12112_27_gram1148_right : Option (Grid 12) := box12112_27_gram1148_rightRows.map Grid.ofRows
private theorem box12112_27_gram1148_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1148_run96 0 0 3 6 (138299053264921) true = box12112_27_gram1148_right := by decide +kernel

private def box12112_27_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1148_left.bind (run row12112Orientation.signs 22 0xb271b2414285847374b271b2b172b142743272b1b261b421432142304296b172b14264326132b261b4214321))).map Grid.toRows)
private def box12112_27_gram1149_run0 : Option (Grid 12) := box12112_27_gram1149_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1149_run0_eq : (box12112_27_gram1148_left.bind (run row12112Orientation.signs 22 0xb271b2414285847374b271b2b172b142743272b1b261b421432142304296b172b14264326132b261b4214321)) = box12112_27_gram1149_run0 := by decide +kernel

private theorem box12112_27_gram1149_run : box12112_27_gram1148_left.bind (run row12112Orientation.signs 22 0xb271b2414285847374b271b2b172b142743272b1b261b421432142304296b172b14264326132b261b4214321) = box12112_27_gram1149_run0 :=
  box12112_27_gram1149_run0_eq

def box12112_27_gram1149 : Tree 12 := .close 22 0xb271b2414285847374b271b2b172b142743272b1b261b421432142304296b172b14264326132b261b4214321
private theorem box12112_27_gram1149_checked : box12112_27_gram1149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1148_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1149_run (by decide +kernel)

private def box12112_27_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1148_right.bind (run row12112Orientation.signs 31 0xb271b2414285847374b271b2b172b142b432743272b1b26143214230b3874296b386b87386736482b172b362b1426132b26140317621b421432142306130))).map Grid.toRows)
private def box12112_27_gram1150_run0 : Option (Grid 12) := box12112_27_gram1150_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1150_run0_eq : (box12112_27_gram1148_right.bind (run row12112Orientation.signs 31 0xb271b2414285847374b271b2b172b142b432743272b1b26143214230b3874296b386b87386736482b172b362b1426132b26140317621b421432142306130)) = box12112_27_gram1150_run0 := by decide +kernel

private theorem box12112_27_gram1150_run : box12112_27_gram1148_right.bind (run row12112Orientation.signs 31 0xb271b2414285847374b271b2b172b142b432743272b1b26143214230b3874296b386b87386736482b172b362b1426132b26140317621b421432142306130) = box12112_27_gram1150_run0 :=
  box12112_27_gram1150_run0_eq

def box12112_27_gram1150 : Tree 12 := .close 31 0xb271b2414285847374b271b2b172b142b432743272b1b26143214230b3874296b386b87386736482b172b362b1426132b26140317621b421432142306130
private theorem box12112_27_gram1150_checked : box12112_27_gram1150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1148_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1150_run (by decide +kernel)

def box12112_27_gram1148 : Tree 12 := .split 125 0xb3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b421432142304296b1a48453b172a142b2614031b4216421432142304296b1a44031b4216421432142304296b1a46482b172a142b261403143214230429684536482b172b2614031432142304296b1a484536482a142403143214230429684536482403143214230429684536482403143214230429684536482403143214230 3 6 (138299053264921) box12112_27_gram1149 box12112_27_gram1150
private theorem box12112_27_gram1148_checked : box12112_27_gram1148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1147_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1148_run box12112_27_gram1148_left_eq box12112_27_gram1148_right_eq box12112_27_gram1149_checked box12112_27_gram1150_checked

private def box12112_27_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1147_right.bind (run row12112Orientation.signs 2 0x21838162))).map Grid.toRows)
private def box12112_27_gram1151_run0 : Option (Grid 12) := box12112_27_gram1151_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1151_run0_eq : (box12112_27_gram1147_right.bind (run row12112Orientation.signs 2 0x21838162)) = box12112_27_gram1151_run0 := by decide +kernel

private theorem box12112_27_gram1151_run : box12112_27_gram1147_right.bind (run row12112Orientation.signs 2 0x21838162) = box12112_27_gram1151_run0 :=
  box12112_27_gram1151_run0_eq

def box12112_27_gram1151 : Tree 12 := .close 2 0x21838162
private theorem box12112_27_gram1151_checked : box12112_27_gram1151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1147_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1151_run (by decide +kernel)

def box12112_27_gram1147 : Tree 12 := .split 47 0x845340314321b1324251b432513243214230b387b873b263b3625142403143214230b387b873b263b3624031432142304210b387b873b26340314321b3624391b120b387a194b863b2637263b06393629162927172617683726361326032 2 8 (-86462469956180) box12112_27_gram1148 box12112_27_gram1151
private theorem box12112_27_gram1147_checked : box12112_27_gram1147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1146_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1147_run box12112_27_gram1147_left_eq box12112_27_gram1147_right_eq box12112_27_gram1148_checked box12112_27_gram1151_checked

private def box12112_27_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1146_right.bind (run row12112Orientation.signs 3 0xb387b386b863))).map Grid.toRows)
private def box12112_27_gram1152_run0 : Option (Grid 12) := box12112_27_gram1152_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1152_run0_eq : (box12112_27_gram1146_right.bind (run row12112Orientation.signs 3 0xb387b386b863)) = box12112_27_gram1152_run0 := by decide +kernel

private theorem box12112_27_gram1152_run : box12112_27_gram1146_right.bind (run row12112Orientation.signs 3 0xb387b386b863) = box12112_27_gram1152_run0 :=
  box12112_27_gram1152_run0_eq

def box12112_27_gram1152 : Tree 12 := .close 3 0xb387b386b863
private theorem box12112_27_gram1152_checked : box12112_27_gram1152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1146_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1152_run (by decide +kernel)

def box12112_27_gram1146 : Tree 12 := .split 23 0xb387b8733210b3868673762121304210321061322130321072837632213061203210728321303210425372302130 3 6 (161852697455138) box12112_27_gram1147 box12112_27_gram1152
private theorem box12112_27_gram1146_checked : box12112_27_gram1146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1130_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1146_run box12112_27_gram1146_left_eq box12112_27_gram1146_right_eq box12112_27_gram1147_checked box12112_27_gram1152_checked

def box12112_27_gram1130 : Tree 12 := .split 0 0x0 2 3 (91781040781771) box12112_27_gram1131 box12112_27_gram1146
theorem box12112_27_gram1130_checked : box12112_27_gram1130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1108_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1130_run box12112_27_gram1130_left_eq box12112_27_gram1130_right_eq box12112_27_gram1131_checked box12112_27_gram1146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
