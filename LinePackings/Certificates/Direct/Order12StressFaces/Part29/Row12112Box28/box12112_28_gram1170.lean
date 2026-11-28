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
private theorem box12112_28_gram1170_run : box12112_28_gram1148_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1148_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1148_right

private def box12112_28_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1148_right 0 0 2 3 (92192554447821) false).map Grid.toRows)
private def box12112_28_gram1170_left : Option (Grid 12) := box12112_28_gram1170_leftRows.map Grid.ofRows
private theorem box12112_28_gram1170_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1148_right 0 0 2 3 (92192554447821) false = box12112_28_gram1170_left := by decide +kernel

private def box12112_28_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1148_right 0 0 2 3 (92192554447821) true).map Grid.toRows)
private def box12112_28_gram1170_right : Option (Grid 12) := box12112_28_gram1170_rightRows.map Grid.ofRows
private theorem box12112_28_gram1170_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1148_right 0 0 2 3 (92192554447821) true = box12112_28_gram1170_right := by decide +kernel

private def box12112_28_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1170_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_28_gram1171_run0 : Option (Grid 12) := box12112_28_gram1171_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1171_run0_eq : (box12112_28_gram1170_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_28_gram1171_run0 := by decide +kernel

private theorem box12112_28_gram1171_run : box12112_28_gram1170_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_28_gram1171_run0 :=
  box12112_28_gram1171_run0_eq

private def box12112_28_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1171_run0 0 0 3 6 (162097442982182) false).map Grid.toRows)
private def box12112_28_gram1171_left : Option (Grid 12) := box12112_28_gram1171_leftRows.map Grid.ofRows
private theorem box12112_28_gram1171_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1171_run0 0 0 3 6 (162097442982182) false = box12112_28_gram1171_left := by decide +kernel

private def box12112_28_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1171_run0 0 0 3 6 (162097442982182) true).map Grid.toRows)
private def box12112_28_gram1171_right : Option (Grid 12) := box12112_28_gram1171_rightRows.map Grid.ofRows
private theorem box12112_28_gram1171_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1171_run0 0 0 3 6 (162097442982182) true = box12112_28_gram1171_right := by decide +kernel

private def box12112_28_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1171_left.bind (run row12112Orientation.signs 4 0x7063768386736130))).map Grid.toRows)
private def box12112_28_gram1172_run0 : Option (Grid 12) := box12112_28_gram1172_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1172_run0_eq : (box12112_28_gram1171_left.bind (run row12112Orientation.signs 4 0x7063768386736130)) = box12112_28_gram1172_run0 := by decide +kernel

private theorem box12112_28_gram1172_run : box12112_28_gram1171_left.bind (run row12112Orientation.signs 4 0x7063768386736130) = box12112_28_gram1172_run0 :=
  box12112_28_gram1172_run0_eq

private def box12112_28_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1172_run0 0 0 2 8 (-73869947641293) false).map Grid.toRows)
private def box12112_28_gram1172_left : Option (Grid 12) := box12112_28_gram1172_leftRows.map Grid.ofRows
private theorem box12112_28_gram1172_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1172_run0 0 0 2 8 (-73869947641293) false = box12112_28_gram1172_left := by decide +kernel

private def box12112_28_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1172_run0 0 0 2 8 (-73869947641293) true).map Grid.toRows)
private def box12112_28_gram1172_right : Option (Grid 12) := box12112_28_gram1172_rightRows.map Grid.ofRows
private theorem box12112_28_gram1172_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1172_run0 0 0 2 8 (-73869947641293) true = box12112_28_gram1172_right := by decide +kernel

private def box12112_28_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1172_left.bind (run row12112Orientation.signs 4 0xb387b863b2636582))).map Grid.toRows)
private def box12112_28_gram1173_run0 : Option (Grid 12) := box12112_28_gram1173_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1173_run0_eq : (box12112_28_gram1172_left.bind (run row12112Orientation.signs 4 0xb387b863b2636582)) = box12112_28_gram1173_run0 := by decide +kernel

private theorem box12112_28_gram1173_run : box12112_28_gram1172_left.bind (run row12112Orientation.signs 4 0xb387b863b2636582) = box12112_28_gram1173_run0 :=
  box12112_28_gram1173_run0_eq

private def box12112_28_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1173_run0 0 0 2 3 (60485458353265) false).map Grid.toRows)
private def box12112_28_gram1173_left : Option (Grid 12) := box12112_28_gram1173_leftRows.map Grid.ofRows
private theorem box12112_28_gram1173_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1173_run0 0 0 2 3 (60485458353265) false = box12112_28_gram1173_left := by decide +kernel

private def box12112_28_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1173_run0 0 0 2 3 (60485458353265) true).map Grid.toRows)
private def box12112_28_gram1173_right : Option (Grid 12) := box12112_28_gram1173_rightRows.map Grid.ofRows
private theorem box12112_28_gram1173_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1173_run0 0 0 2 3 (60485458353265) true = box12112_28_gram1173_right := by decide +kernel

private def box12112_28_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1173_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_28_gram1174_run0 : Option (Grid 12) := box12112_28_gram1174_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1174_run0_eq : (box12112_28_gram1173_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362)) = box12112_28_gram1174_run0 := by decide +kernel

private theorem box12112_28_gram1174_run : box12112_28_gram1173_left.bind (run row12112Orientation.signs 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362) = box12112_28_gram1174_run0 :=
  box12112_28_gram1174_run0_eq

def box12112_28_gram1174 : Tree 12 := .close 12 0x32b6b283b873b362b387b873b263b362b387b873b263b362
private theorem box12112_28_gram1174_checked : box12112_28_gram1174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1173_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1174_run (by decide +kernel)

private def box12112_28_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1173_right.bind (run row12112Orientation.signs 25 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638162613260322130))).map Grid.toRows)
private def box12112_28_gram1175_run0 : Option (Grid 12) := box12112_28_gram1175_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1175_run0_eq : (box12112_28_gram1173_right.bind (run row12112Orientation.signs 25 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638162613260322130)) = box12112_28_gram1175_run0 := by decide +kernel

private theorem box12112_28_gram1175_run : box12112_28_gram1173_right.bind (run row12112Orientation.signs 25 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638162613260322130) = box12112_28_gram1175_run0 :=
  box12112_28_gram1175_run0_eq

private def box12112_28_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1175_run0 0 0 3 6 (138573812578753) false).map Grid.toRows)
private def box12112_28_gram1175_left : Option (Grid 12) := box12112_28_gram1175_leftRows.map Grid.ofRows
private theorem box12112_28_gram1175_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1175_run0 0 0 3 6 (138573812578753) false = box12112_28_gram1175_left := by decide +kernel

private def box12112_28_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1175_run0 0 0 3 6 (138573812578753) true).map Grid.toRows)
private def box12112_28_gram1175_right : Option (Grid 12) := box12112_28_gram1175_rightRows.map Grid.ofRows
private theorem box12112_28_gram1175_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1175_run0 0 0 3 6 (138573812578753) true = box12112_28_gram1175_right := by decide +kernel

private def box12112_28_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1175_left.bind (run row12112Orientation.signs 10 0x86737632728575637683b1737263516265326132))).map Grid.toRows)
private def box12112_28_gram1176_run0 : Option (Grid 12) := box12112_28_gram1176_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1176_run0_eq : (box12112_28_gram1175_left.bind (run row12112Orientation.signs 10 0x86737632728575637683b1737263516265326132)) = box12112_28_gram1176_run0 := by decide +kernel

private theorem box12112_28_gram1176_run : box12112_28_gram1175_left.bind (run row12112Orientation.signs 10 0x86737632728575637683b1737263516265326132) = box12112_28_gram1176_run0 :=
  box12112_28_gram1176_run0_eq

private def box12112_28_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1176_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram1176_left : Option (Grid 12) := box12112_28_gram1176_leftRows.map Grid.ofRows
private theorem box12112_28_gram1176_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1176_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram1176_left := by decide +kernel

private def box12112_28_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1176_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram1176_right : Option (Grid 12) := box12112_28_gram1176_rightRows.map Grid.ofRows
private theorem box12112_28_gram1176_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1176_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram1176_right := by decide +kernel

private def box12112_28_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1176_left.bind (run row12112Orientation.signs 3 0x5186b2637285))).map Grid.toRows)
private def box12112_28_gram1177_run0 : Option (Grid 12) := box12112_28_gram1177_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1177_run0_eq : (box12112_28_gram1176_left.bind (run row12112Orientation.signs 3 0x5186b2637285)) = box12112_28_gram1177_run0 := by decide +kernel

private theorem box12112_28_gram1177_run : box12112_28_gram1176_left.bind (run row12112Orientation.signs 3 0x5186b2637285) = box12112_28_gram1177_run0 :=
  box12112_28_gram1177_run0_eq

private def box12112_28_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1177_run0 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram1177_left : Option (Grid 12) := box12112_28_gram1177_leftRows.map Grid.ofRows
private theorem box12112_28_gram1177_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1177_run0 0 0 2 3 (76339006400543) false = box12112_28_gram1177_left := by decide +kernel

private def box12112_28_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1177_run0 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram1177_right : Option (Grid 12) := box12112_28_gram1177_rightRows.map Grid.ofRows
private theorem box12112_28_gram1177_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1177_run0 0 0 2 3 (76339006400543) true = box12112_28_gram1177_right := by decide +kernel

private def box12112_28_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1177_left.bind (run row12112Orientation.signs 4 0x32b77283b263b362))).map Grid.toRows)
private def box12112_28_gram1178_run0 : Option (Grid 12) := box12112_28_gram1178_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1178_run0_eq : (box12112_28_gram1177_left.bind (run row12112Orientation.signs 4 0x32b77283b263b362)) = box12112_28_gram1178_run0 := by decide +kernel

private theorem box12112_28_gram1178_run : box12112_28_gram1177_left.bind (run row12112Orientation.signs 4 0x32b77283b263b362) = box12112_28_gram1178_run0 :=
  box12112_28_gram1178_run0_eq

def box12112_28_gram1178 : Tree 12 := .close 4 0x32b77283b263b362
private theorem box12112_28_gram1178_checked : box12112_28_gram1178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1177_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1178_run (by decide +kernel)

private def box12112_28_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1177_right.bind (run row12112Orientation.signs 32 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b37240314321b263b3724391b362936292716521421072857563b263726342535182b36291628162b062653261325132603292712130))).map Grid.toRows)
private def box12112_28_gram1179_run0 : Option (Grid 12) := box12112_28_gram1179_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1179_run0_eq : (box12112_28_gram1177_right.bind (run row12112Orientation.signs 32 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b37240314321b263b3724391b362936292716521421072857563b263726342535182b36291628162b062653261325132603292712130)) = box12112_28_gram1179_run0 := by decide +kernel

private def box12112_28_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1179_run0.bind (run row12112Orientation.signs 14 0xb263b372b362403143214230b263b372b362403143214230b263b372))).map Grid.toRows)
private def box12112_28_gram1179_run32 : Option (Grid 12) := box12112_28_gram1179_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1179_run32_eq : (box12112_28_gram1179_run0.bind (run row12112Orientation.signs 14 0xb263b372b362403143214230b263b372b362403143214230b263b372)) = box12112_28_gram1179_run32 := by decide +kernel

private theorem box12112_28_gram1179_run : box12112_28_gram1177_right.bind (run row12112Orientation.signs 46 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b37240314321b263b3724391b362936292716521421072857563b263726342535182b36291628162b062653261325132603292712130) = box12112_28_gram1179_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b37240314321b263b3724391b362936292716521421072857563b263726342535182b36291628162b062653261325132603292712130 box12112_28_gram1179_run0_eq (box12112_28_gram1179_run32_eq)

private def box12112_28_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1179_run32 0 0 3 6 (126811997377039) false).map Grid.toRows)
private def box12112_28_gram1179_left : Option (Grid 12) := box12112_28_gram1179_leftRows.map Grid.ofRows
private theorem box12112_28_gram1179_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1179_run32 0 0 3 6 (126811997377039) false = box12112_28_gram1179_left := by decide +kernel

private def box12112_28_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1179_run32 0 0 3 6 (126811997377039) true).map Grid.toRows)
private def box12112_28_gram1179_right : Option (Grid 12) := box12112_28_gram1179_rightRows.map Grid.ofRows
private theorem box12112_28_gram1179_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1179_run32 0 0 3 6 (126811997377039) true = box12112_28_gram1179_right := by decide +kernel

private def box12112_28_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1179_left.bind (run row12112Orientation.signs 32 0x9642643292b142b1b271b941b241b42143214296b194917474b2b17264514251b4217421b980423074ba54baa7b84296a8b57483b873b563b2637263b063b4538453b582b372b172b362645140314321423054ba53867683b8738673b563b263b372b362916290627632b432b13261326032403143214230))).map Grid.toRows)
private def box12112_28_gram1180_run0 : Option (Grid 12) := box12112_28_gram1180_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1180_run0_eq : (box12112_28_gram1179_left.bind (run row12112Orientation.signs 32 0x9642643292b142b1b271b941b241b42143214296b194917474b2b17264514251b4217421b980423074ba54baa7b84296a8b57483b873b563b2637263b063b4538453b582b372b172b362645140314321423054ba53867683b8738673b563b263b372b362916290627632b432b13261326032403143214230)) = box12112_28_gram1180_run0 := by decide +kernel

private def box12112_28_gram1180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1180_run0.bind (run row12112Orientation.signs 28 0x9642643292b142b1b271b941b241b42143214296b194917474b2b17264514251b4217421b980423074ba54baa7b84296a8b57483b873b563))).map Grid.toRows)
private def box12112_28_gram1180_run32 : Option (Grid 12) := box12112_28_gram1180_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1180_run32_eq : (box12112_28_gram1180_run0.bind (run row12112Orientation.signs 28 0x9642643292b142b1b271b941b241b42143214296b194917474b2b17264514251b4217421b980423074ba54baa7b84296a8b57483b873b563)) = box12112_28_gram1180_run32 := by decide +kernel

private theorem box12112_28_gram1180_run : box12112_28_gram1179_left.bind (run row12112Orientation.signs 60 0x9642643292b142b1b271b941b241b42143214296b194917474b2b17264514251b4217421b980423074ba54baa7b84296a8b57483b873b563b2637263b063b4538453b582b372b172b362645140314321423054ba53867683b8738673b563b263b372b362916290627632b432b13261326032403143214230) = box12112_28_gram1180_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x9642643292b142b1b271b941b241b42143214296b194917474b2b17264514251b4217421b980423074ba54baa7b84296a8b57483b873b563b2637263b063b4538453b582b372b172b362645140314321423054ba53867683b8738673b563b263b372b362916290627632b432b13261326032403143214230 box12112_28_gram1180_run0_eq (box12112_28_gram1180_run32_eq)

def box12112_28_gram1180 : Tree 12 := .close 60 0x9642643292b142b1b271b941b241b42143214296b194917474b2b17264514251b4217421b980423074ba54baa7b84296a8b57483b873b563b2637263b063b4538453b582b372b172b362645140314321423054ba53867683b8738673b563b263b372b362916290627632b432b13261326032403143214230
private theorem box12112_28_gram1180_checked : box12112_28_gram1180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1179_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1180_run (by decide +kernel)

private def box12112_28_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1179_right.bind (run row12112Orientation.signs 32 0xb154b5835183b873817371b2b372b172b362b142513242b1b451213054ba32b642965386b583b8738673b563b263b372b172b362b13264516521b421423054bab183b563b2635182b372b172b36281627632b4326132403143214230))).map Grid.toRows)
private def box12112_28_gram1181_run0 : Option (Grid 12) := box12112_28_gram1181_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1181_run0_eq : (box12112_28_gram1179_right.bind (run row12112Orientation.signs 32 0xb154b5835183b873817371b2b372b172b362b142513242b1b451213054ba32b642965386b583b8738673b563b263b372b172b362b13264516521b421423054bab183b563b2635182b372b172b36281627632b4326132403143214230)) = box12112_28_gram1181_run0 := by decide +kernel

private def box12112_28_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1181_run0.bind (run row12112Orientation.signs 14 0xb154b5835183b873817371b2b372b172b362b142513242b1b4512130))).map Grid.toRows)
private def box12112_28_gram1181_run32 : Option (Grid 12) := box12112_28_gram1181_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1181_run32_eq : (box12112_28_gram1181_run0.bind (run row12112Orientation.signs 14 0xb154b5835183b873817371b2b372b172b362b142513242b1b4512130)) = box12112_28_gram1181_run32 := by decide +kernel

private theorem box12112_28_gram1181_run : box12112_28_gram1179_right.bind (run row12112Orientation.signs 46 0xb154b5835183b873817371b2b372b172b362b142513242b1b451213054ba32b642965386b583b8738673b563b263b372b172b362b13264516521b421423054bab183b563b2635182b372b172b36281627632b4326132403143214230) = box12112_28_gram1181_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb154b5835183b873817371b2b372b172b362b142513242b1b451213054ba32b642965386b583b8738673b563b263b372b172b362b13264516521b421423054bab183b563b2635182b372b172b36281627632b4326132403143214230 box12112_28_gram1181_run0_eq (box12112_28_gram1181_run32_eq)

def box12112_28_gram1181 : Tree 12 := .close 46 0xb154b5835183b873817371b2b372b172b362b142513242b1b451213054ba32b642965386b583b8738673b563b263b372b172b362b13264516521b421423054bab183b563b2635182b372b172b36281627632b4326132403143214230
private theorem box12112_28_gram1181_checked : box12112_28_gram1181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1179_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1181_run (by decide +kernel)

def box12112_28_gram1179 : Tree 12 := .split 46 0xb263b372b362403143214230b263b372b362403143214230b263b372b362403143214210b263b37240314321b263b3724391b362936292716521421072857563b263726342535182b36291628162b062653261325132603292712130 3 6 (126811997377039) box12112_28_gram1180 box12112_28_gram1181
private theorem box12112_28_gram1179_checked : box12112_28_gram1179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1177_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1179_run box12112_28_gram1179_left_eq box12112_28_gram1179_right_eq box12112_28_gram1180_checked box12112_28_gram1181_checked

def box12112_28_gram1177 : Tree 12 := .split 3 0x5186b2637285 2 3 (76339006400543) box12112_28_gram1178 box12112_28_gram1179
private theorem box12112_28_gram1177_checked : box12112_28_gram1177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1176_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1177_run box12112_28_gram1177_left_eq box12112_28_gram1177_right_eq box12112_28_gram1178_checked box12112_28_gram1179_checked

private def box12112_28_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1176_right.bind (run row12112Orientation.signs 5 0x63203210218360828162))).map Grid.toRows)
private def box12112_28_gram1182_run0 : Option (Grid 12) := box12112_28_gram1182_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1182_run0_eq : (box12112_28_gram1176_right.bind (run row12112Orientation.signs 5 0x63203210218360828162)) = box12112_28_gram1182_run0 := by decide +kernel

private theorem box12112_28_gram1182_run : box12112_28_gram1176_right.bind (run row12112Orientation.signs 5 0x63203210218360828162) = box12112_28_gram1182_run0 :=
  box12112_28_gram1182_run0_eq

def box12112_28_gram1182 : Tree 12 := .close 5 0x63203210218360828162
private theorem box12112_28_gram1182_checked : box12112_28_gram1182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1176_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1182_run (by decide +kernel)

def box12112_28_gram1176 : Tree 12 := .split 10 0x86737632728575637683b1737263516265326132 2 8 (-96415740332584) box12112_28_gram1177 box12112_28_gram1182
private theorem box12112_28_gram1176_checked : box12112_28_gram1176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1175_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1176_run box12112_28_gram1176_left_eq box12112_28_gram1176_right_eq box12112_28_gram1177_checked box12112_28_gram1182_checked

private def box12112_28_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1175_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b3626132726176212130b38732b6b286728576836583b873867375637263b3625162653261327630))).map Grid.toRows)
private def box12112_28_gram1183_run0 : Option (Grid 12) := box12112_28_gram1183_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1183_run0_eq : (box12112_28_gram1175_right.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b3626132726176212130b38732b6b286728576836583b873867375637263b3625162653261327630)) = box12112_28_gram1183_run0 := by decide +kernel

private def box12112_28_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1183_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36253625162635265326132513243917621))).map Grid.toRows)
private def box12112_28_gram1183_run32 : Option (Grid 12) := box12112_28_gram1183_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1183_run32_eq : (box12112_28_gram1183_run0.bind (run row12112Orientation.signs 32 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36253625162635265326132513243917621)) = box12112_28_gram1183_run32 := by decide +kernel

private def box12112_28_gram1183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1183_run32.bind (run row12112Orientation.signs 15 0xb1545493b5839583b873b563b1729562b362536251626352b432b1326132))).map Grid.toRows)
private def box12112_28_gram1183_run64 : Option (Grid 12) := box12112_28_gram1183_run64Rows.map Grid.ofRows
private theorem box12112_28_gram1183_run64_eq : (box12112_28_gram1183_run32.bind (run row12112Orientation.signs 15 0xb1545493b5839583b873b563b1729562b362536251626352b432b1326132)) = box12112_28_gram1183_run64 := by decide +kernel

private theorem box12112_28_gram1183_run : box12112_28_gram1175_right.bind (run row12112Orientation.signs 79 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b3626132726176212130b38732b6b286728576836583b873867375637263b3625162653261327630) = box12112_28_gram1183_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b3626132726176212130b38732b6b286728576836583b873867375637263b3625162653261327630 box12112_28_gram1183_run0_eq (run_from_eq row12112Orientation.signs 32 15 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b36253625162635265326132513243917621 box12112_28_gram1183_run32_eq (box12112_28_gram1183_run64_eq))

def box12112_28_gram1183 : Tree 12 := .close 79 0xb1545493b5839583b873b563b1729562b362536251626352b432b13261325132435142516521432121304210b38793b632b65386b286728582b372b3549395836583b973b8738673b2634253b362536251626352653261325132439176212130b38793b632b65386b28651867285b873867375639172b3626132726176212130b38732b6b286728576836583b873867375637263b3625162653261327630
private theorem box12112_28_gram1183_checked : box12112_28_gram1183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1175_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1183_run (by decide +kernel)

def box12112_28_gram1175 : Tree 12 := .split 25 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2638162613260322130 3 6 (138573812578753) box12112_28_gram1176 box12112_28_gram1183
private theorem box12112_28_gram1175_checked : box12112_28_gram1175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1173_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1175_run box12112_28_gram1175_left_eq box12112_28_gram1175_right_eq box12112_28_gram1176_checked box12112_28_gram1183_checked

def box12112_28_gram1173 : Tree 12 := .split 4 0xb387b863b2636582 2 3 (60485458353265) box12112_28_gram1174 box12112_28_gram1175
private theorem box12112_28_gram1173_checked : box12112_28_gram1173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1172_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1173_run box12112_28_gram1173_left_eq box12112_28_gram1173_right_eq box12112_28_gram1174_checked box12112_28_gram1175_checked

private def box12112_28_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1172_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620))).map Grid.toRows)
private def box12112_28_gram1184_run0 : Option (Grid 12) := box12112_28_gram1184_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1184_run0_eq : (box12112_28_gram1172_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620)) = box12112_28_gram1184_run0 := by decide +kernel

private theorem box12112_28_gram1184_run : box12112_28_gram1172_right.bind (run row12112Orientation.signs 7 0x80b7b0867083b863608280628620) = box12112_28_gram1184_run0 :=
  box12112_28_gram1184_run0_eq

def box12112_28_gram1184 : Tree 12 := .close 7 0x80b7b0867083b863608280628620
private theorem box12112_28_gram1184_checked : box12112_28_gram1184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1172_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1184_run (by decide +kernel)

def box12112_28_gram1172 : Tree 12 := .split 4 0x7063768386736130 2 8 (-73869947641293) box12112_28_gram1173 box12112_28_gram1184
private theorem box12112_28_gram1172_checked : box12112_28_gram1172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1171_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1172_run box12112_28_gram1172_left_eq box12112_28_gram1172_right_eq box12112_28_gram1173_checked box12112_28_gram1184_checked

private def box12112_28_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1171_right.bind (run row12112Orientation.signs 3 0xb387b386b863))).map Grid.toRows)
private def box12112_28_gram1185_run0 : Option (Grid 12) := box12112_28_gram1185_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1185_run0_eq : (box12112_28_gram1171_right.bind (run row12112Orientation.signs 3 0xb387b386b863)) = box12112_28_gram1185_run0 := by decide +kernel

private theorem box12112_28_gram1185_run : box12112_28_gram1171_right.bind (run row12112Orientation.signs 3 0xb387b386b863) = box12112_28_gram1185_run0 :=
  box12112_28_gram1185_run0_eq

def box12112_28_gram1185 : Tree 12 := .close 3 0xb387b386b863
private theorem box12112_28_gram1185_checked : box12112_28_gram1185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1171_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1185_run (by decide +kernel)

def box12112_28_gram1171 : Tree 12 := .split 1 0x6032 3 6 (162097442982182) box12112_28_gram1172 box12112_28_gram1185
private theorem box12112_28_gram1171_checked : box12112_28_gram1171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1170_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1171_run box12112_28_gram1171_left_eq box12112_28_gram1171_right_eq box12112_28_gram1172_checked box12112_28_gram1185_checked

private def box12112_28_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1170_right.bind (run row12112Orientation.signs 19 0x7283823121304210321081626132603221303210867321306120321021303210425372302130))).map Grid.toRows)
private def box12112_28_gram1186_run0 : Option (Grid 12) := box12112_28_gram1186_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1186_run0_eq : (box12112_28_gram1170_right.bind (run row12112Orientation.signs 19 0x7283823121304210321081626132603221303210867321306120321021303210425372302130)) = box12112_28_gram1186_run0 := by decide +kernel

private theorem box12112_28_gram1186_run : box12112_28_gram1170_right.bind (run row12112Orientation.signs 19 0x7283823121304210321081626132603221303210867321306120321021303210425372302130) = box12112_28_gram1186_run0 :=
  box12112_28_gram1186_run0_eq

private def box12112_28_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1186_run0 0 0 3 6 (162097442982182) false).map Grid.toRows)
private def box12112_28_gram1186_left : Option (Grid 12) := box12112_28_gram1186_leftRows.map Grid.ofRows
private theorem box12112_28_gram1186_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1186_run0 0 0 3 6 (162097442982182) false = box12112_28_gram1186_left := by decide +kernel

private def box12112_28_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1186_run0 0 0 3 6 (162097442982182) true).map Grid.toRows)
private def box12112_28_gram1186_right : Option (Grid 12) := box12112_28_gram1186_rightRows.map Grid.ofRows
private theorem box12112_28_gram1186_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1186_run0 0 0 3 6 (162097442982182) true = box12112_28_gram1186_right := by decide +kernel

private def box12112_28_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1186_left.bind (run row12112Orientation.signs 32 0xb432b1324251403143214230b387b8735132b3625142403143214230b387b873b2634031432142304210b387b873b362403143218673b2634391b387b8737263b36293629162927172617621b1207683b2637263b06361326032))).map Grid.toRows)
private def box12112_28_gram1187_run0 : Option (Grid 12) := box12112_28_gram1187_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1187_run0_eq : (box12112_28_gram1186_left.bind (run row12112Orientation.signs 32 0xb432b1324251403143214230b387b8735132b3625142403143214230b387b873b2634031432142304210b387b873b362403143218673b2634391b387b8737263b36293629162927172617621b1207683b2637263b06361326032)) = box12112_28_gram1187_run0 := by decide +kernel

private def box12112_28_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1187_run0.bind (run row12112Orientation.signs 13 0xb432b1324251403143214230b387b8735132b362514240314321))).map Grid.toRows)
private def box12112_28_gram1187_run32 : Option (Grid 12) := box12112_28_gram1187_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1187_run32_eq : (box12112_28_gram1187_run0.bind (run row12112Orientation.signs 13 0xb432b1324251403143214230b387b8735132b362514240314321)) = box12112_28_gram1187_run32 := by decide +kernel

private theorem box12112_28_gram1187_run : box12112_28_gram1186_left.bind (run row12112Orientation.signs 45 0xb432b1324251403143214230b387b8735132b3625142403143214230b387b873b2634031432142304210b387b873b362403143218673b2634391b387b8737263b36293629162927172617621b1207683b2637263b06361326032) = box12112_28_gram1187_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb432b1324251403143214230b387b8735132b3625142403143214230b387b873b2634031432142304210b387b873b362403143218673b2634391b387b8737263b36293629162927172617621b1207683b2637263b06361326032 box12112_28_gram1187_run0_eq (box12112_28_gram1187_run32_eq)

private def box12112_28_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1187_run32 0 0 2 8 (-86219617717569) false).map Grid.toRows)
private def box12112_28_gram1187_left : Option (Grid 12) := box12112_28_gram1187_leftRows.map Grid.ofRows
private theorem box12112_28_gram1187_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1187_run32 0 0 2 8 (-86219617717569) false = box12112_28_gram1187_left := by decide +kernel

private def box12112_28_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1187_run32 0 0 2 8 (-86219617717569) true).map Grid.toRows)
private def box12112_28_gram1187_right : Option (Grid 12) := box12112_28_gram1187_rightRows.map Grid.ofRows
private theorem box12112_28_gram1187_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1187_run32 0 0 2 8 (-86219617717569) true = box12112_28_gram1187_right := by decide +kernel

private def box12112_28_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1187_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4a15484536482a1425432403143214230429684536482403143214230429684536482403143214230429664824031432142308453403143214230))).map Grid.toRows)
private def box12112_28_gram1188_run0 : Option (Grid 12) := box12112_28_gram1188_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1188_run0_eq : (box12112_28_gram1187_left.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4a15484536482a1425432403143214230429684536482403143214230429684536482403143214230429664824031432142308453403143214230)) = box12112_28_gram1188_run0 := by decide +kernel

private def box12112_28_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1188_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b26140314321))).map Grid.toRows)
private def box12112_28_gram1188_run32 : Option (Grid 12) := box12112_28_gram1188_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1188_run32_eq : (box12112_28_gram1188_run0.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b26140314321)) = box12112_28_gram1188_run32 := by decide +kernel

private def box12112_28_gram1188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1188_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296))).map Grid.toRows)
private def box12112_28_gram1188_run64 : Option (Grid 12) := box12112_28_gram1188_run64Rows.map Grid.ofRows
private theorem box12112_28_gram1188_run64_eq : (box12112_28_gram1188_run32.bind (run row12112Orientation.signs 32 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296)) = box12112_28_gram1188_run64 := by decide +kernel

private def box12112_28_gram1188_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1188_run64.bind (run row12112Orientation.signs 31 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230))).map Grid.toRows)
private def box12112_28_gram1188_run96 : Option (Grid 12) := box12112_28_gram1188_run96Rows.map Grid.ofRows
private theorem box12112_28_gram1188_run96_eq : (box12112_28_gram1188_run64.bind (run row12112Orientation.signs 31 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230)) = box12112_28_gram1188_run96 := by decide +kernel

private theorem box12112_28_gram1188_run : box12112_28_gram1187_left.bind (run row12112Orientation.signs 127 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4a15484536482a1425432403143214230429684536482403143214230429684536482403143214230429664824031432142308453403143214230) = box12112_28_gram1188_run96 :=
  run_from_eq row12112Orientation.signs 32 95 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4a15484536482a1425432403143214230429684536482403143214230429684536482403143214230429664824031432142308453403143214230 box12112_28_gram1188_run0_eq (run_from_eq row12112Orientation.signs 32 63 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b26140314321 box12112_28_gram1188_run32_eq (run_from_eq row12112Orientation.signs 32 31 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296 box12112_28_gram1188_run64_eq (box12112_28_gram1188_run96_eq)))

private def box12112_28_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1188_run96 0 0 3 6 (138573812578753) false).map Grid.toRows)
private def box12112_28_gram1188_left : Option (Grid 12) := box12112_28_gram1188_leftRows.map Grid.ofRows
private theorem box12112_28_gram1188_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1188_run96 0 0 3 6 (138573812578753) false = box12112_28_gram1188_left := by decide +kernel

private def box12112_28_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1188_run96 0 0 3 6 (138573812578753) true).map Grid.toRows)
private def box12112_28_gram1188_right : Option (Grid 12) := box12112_28_gram1188_rightRows.map Grid.ofRows
private theorem box12112_28_gram1188_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1188_run96 0 0 3 6 (138573812578753) true = box12112_28_gram1188_right := by decide +kernel

private def box12112_28_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1188_left.bind (run row12112Orientation.signs 32 0x1085517454838473817374b271b27582b14272b142b1b2617521b421742143214230429674837263b172b142b26172614031b4216421432142304296b1a4a1947683b263b172b3629162a14264326132b2614031b42143214230))).map Grid.toRows)
private def box12112_28_gram1189_run0 : Option (Grid 12) := box12112_28_gram1189_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1189_run0_eq : (box12112_28_gram1188_left.bind (run row12112Orientation.signs 32 0x1085517454838473817374b271b27582b14272b142b1b2617521b421742143214230429674837263b172b142b26172614031b4216421432142304296b1a4a1947683b263b172b3629162a14264326132b2614031b42143214230)) = box12112_28_gram1189_run0 := by decide +kernel

private def box12112_28_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1189_run0.bind (run row12112Orientation.signs 13 0x1085517454838473817374b271b27582b14272b142b1b2617521))).map Grid.toRows)
private def box12112_28_gram1189_run32 : Option (Grid 12) := box12112_28_gram1189_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1189_run32_eq : (box12112_28_gram1189_run0.bind (run row12112Orientation.signs 13 0x1085517454838473817374b271b27582b14272b142b1b2617521)) = box12112_28_gram1189_run32 := by decide +kernel

private theorem box12112_28_gram1189_run : box12112_28_gram1188_left.bind (run row12112Orientation.signs 45 0x1085517454838473817374b271b27582b14272b142b1b2617521b421742143214230429674837263b172b142b26172614031b4216421432142304296b1a4a1947683b263b172b3629162a14264326132b2614031b42143214230) = box12112_28_gram1189_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x1085517454838473817374b271b27582b14272b142b1b2617521b421742143214230429674837263b172b142b26172614031b4216421432142304296b1a4a1947683b263b172b3629162a14264326132b2614031b42143214230 box12112_28_gram1189_run0_eq (box12112_28_gram1189_run32_eq)

def box12112_28_gram1189 : Tree 12 := .close 45 0x1085517454838473817374b271b27582b14272b142b1b2617521b421742143214230429674837263b172b142b26172614031b4216421432142304296b1a4a1947683b263b172b3629162a14264326132b2614031b42143214230
private theorem box12112_28_gram1189_checked : box12112_28_gram1189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1188_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1189_run (by decide +kernel)

private def box12112_28_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1188_right.bind (run row12112Orientation.signs 32 0xb15454b3b5835183b8738173b54371b2b172b362b142514242b143514251b42154bab387b5865386b286b8738673b172b3625162b142b432726176216521b387b28676836583b87386737263b36261327621))).map Grid.toRows)
private def box12112_28_gram1190_run0 : Option (Grid 12) := box12112_28_gram1190_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1190_run0_eq : (box12112_28_gram1188_right.bind (run row12112Orientation.signs 32 0xb15454b3b5835183b8738173b54371b2b172b362b142514242b143514251b42154bab387b5865386b286b8738673b172b3625162b142b432726176216521b387b28676836583b87386737263b36261327621)) = box12112_28_gram1190_run0 := by decide +kernel

private def box12112_28_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1190_run0.bind (run row12112Orientation.signs 9 0xb15454b3b5835183b8738173b54371b2b172))).map Grid.toRows)
private def box12112_28_gram1190_run32 : Option (Grid 12) := box12112_28_gram1190_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1190_run32_eq : (box12112_28_gram1190_run0.bind (run row12112Orientation.signs 9 0xb15454b3b5835183b8738173b54371b2b172)) = box12112_28_gram1190_run32 := by decide +kernel

private theorem box12112_28_gram1190_run : box12112_28_gram1188_right.bind (run row12112Orientation.signs 41 0xb15454b3b5835183b8738173b54371b2b172b362b142514242b143514251b42154bab387b5865386b286b8738673b172b3625162b142b432726176216521b387b28676836583b87386737263b36261327621) = box12112_28_gram1190_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb15454b3b5835183b8738173b54371b2b172b362b142514242b143514251b42154bab387b5865386b286b8738673b172b3625162b142b432726176216521b387b28676836583b87386737263b36261327621 box12112_28_gram1190_run0_eq (box12112_28_gram1190_run32_eq)

def box12112_28_gram1190 : Tree 12 := .close 41 0xb15454b3b5835183b8738173b54371b2b172b362b142514242b143514251b42154bab387b5865386b286b8738673b172b3625162b142b432726176216521b387b28676836583b87386737263b36261327621
private theorem box12112_28_gram1190_checked : box12112_28_gram1190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1188_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1190_run (by decide +kernel)

def box12112_28_gram1188 : Tree 12 := .split 127 0xb3874296b1a4a154b8736482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172b362a1425432b2614031b42143214230b3874296b1a4a154b87384536482b172a1425432b2614031b421432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a4a15484536482b172a1425432b2614031432142304296b1a484536482b172a142b2614031432142304296b1a4a15484536482a1425432403143214230429684536482403143214230429684536482403143214230429664824031432142308453403143214230 3 6 (138573812578753) box12112_28_gram1189 box12112_28_gram1190
private theorem box12112_28_gram1188_checked : box12112_28_gram1188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1187_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1188_run box12112_28_gram1188_left_eq box12112_28_gram1188_right_eq box12112_28_gram1189_checked box12112_28_gram1190_checked

private def box12112_28_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1187_right.bind (run row12112Orientation.signs 2 0x21838162))).map Grid.toRows)
private def box12112_28_gram1191_run0 : Option (Grid 12) := box12112_28_gram1191_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1191_run0_eq : (box12112_28_gram1187_right.bind (run row12112Orientation.signs 2 0x21838162)) = box12112_28_gram1191_run0 := by decide +kernel

private theorem box12112_28_gram1191_run : box12112_28_gram1187_right.bind (run row12112Orientation.signs 2 0x21838162) = box12112_28_gram1191_run0 :=
  box12112_28_gram1191_run0_eq

def box12112_28_gram1191 : Tree 12 := .close 2 0x21838162
private theorem box12112_28_gram1191_checked : box12112_28_gram1191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1187_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1191_run (by decide +kernel)

def box12112_28_gram1187 : Tree 12 := .split 45 0xb432b1324251403143214230b387b8735132b3625142403143214230b387b873b2634031432142304210b387b873b362403143218673b2634391b387b8737263b36293629162927172617621b1207683b2637263b06361326032 2 8 (-86219617717569) box12112_28_gram1188 box12112_28_gram1191
private theorem box12112_28_gram1187_checked : box12112_28_gram1187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1186_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1187_run box12112_28_gram1187_left_eq box12112_28_gram1187_right_eq box12112_28_gram1188_checked box12112_28_gram1191_checked

private def box12112_28_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1186_right.bind (run row12112Orientation.signs 9 0x217676836183867381626132762186306130))).map Grid.toRows)
private def box12112_28_gram1192_run0 : Option (Grid 12) := box12112_28_gram1192_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1192_run0_eq : (box12112_28_gram1186_right.bind (run row12112Orientation.signs 9 0x217676836183867381626132762186306130)) = box12112_28_gram1192_run0 := by decide +kernel

private theorem box12112_28_gram1192_run : box12112_28_gram1186_right.bind (run row12112Orientation.signs 9 0x217676836183867381626132762186306130) = box12112_28_gram1192_run0 :=
  box12112_28_gram1192_run0_eq

def box12112_28_gram1192 : Tree 12 := .close 9 0x217676836183867381626132762186306130
private theorem box12112_28_gram1192_checked : box12112_28_gram1192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1186_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1192_run (by decide +kernel)

def box12112_28_gram1186 : Tree 12 := .split 19 0x7283823121304210321081626132603221303210867321306120321021303210425372302130 3 6 (162097442982182) box12112_28_gram1187 box12112_28_gram1192
private theorem box12112_28_gram1186_checked : box12112_28_gram1186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1170_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1186_run box12112_28_gram1186_left_eq box12112_28_gram1186_right_eq box12112_28_gram1187_checked box12112_28_gram1192_checked

def box12112_28_gram1170 : Tree 12 := .split 0 0x0 2 3 (92192554447821) box12112_28_gram1171 box12112_28_gram1186
theorem box12112_28_gram1170_checked : box12112_28_gram1170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1148_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1170_run box12112_28_gram1170_left_eq box12112_28_gram1170_right_eq box12112_28_gram1171_checked box12112_28_gram1186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
