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
private def box12112_28_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1048_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_28_gram1049_run0 : Option (Grid 12) := box12112_28_gram1049_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1049_run0_eq : (box12112_28_gram1048_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_28_gram1049_run0 := by decide +kernel

private theorem box12112_28_gram1049_run : box12112_28_gram1048_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_28_gram1049_run0 :=
  box12112_28_gram1049_run0_eq

private def box12112_28_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1049_run0 0 0 2 3 (60485458353265) false).map Grid.toRows)
private def box12112_28_gram1049_left : Option (Grid 12) := box12112_28_gram1049_leftRows.map Grid.ofRows
private theorem box12112_28_gram1049_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1049_run0 0 0 2 3 (60485458353265) false = box12112_28_gram1049_left := by decide +kernel

private def box12112_28_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1049_run0 0 0 2 3 (60485458353265) true).map Grid.toRows)
private def box12112_28_gram1049_right : Option (Grid 12) := box12112_28_gram1049_rightRows.map Grid.ofRows
private theorem box12112_28_gram1049_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1049_run0 0 0 2 3 (60485458353265) true = box12112_28_gram1049_right := by decide +kernel

private def box12112_28_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1049_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_28_gram1050_run0 : Option (Grid 12) := box12112_28_gram1050_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1050_run0_eq : (box12112_28_gram1049_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_28_gram1050_run0 := by decide +kernel

private theorem box12112_28_gram1050_run : box12112_28_gram1049_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_28_gram1050_run0 :=
  box12112_28_gram1050_run0_eq

private def box12112_28_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1050_run0 0 0 3 6 (91526551771896) false).map Grid.toRows)
private def box12112_28_gram1050_left : Option (Grid 12) := box12112_28_gram1050_leftRows.map Grid.ofRows
private theorem box12112_28_gram1050_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1050_run0 0 0 3 6 (91526551771896) false = box12112_28_gram1050_left := by decide +kernel

private def box12112_28_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1050_run0 0 0 3 6 (91526551771896) true).map Grid.toRows)
private def box12112_28_gram1050_right : Option (Grid 12) := box12112_28_gram1050_rightRows.map Grid.ofRows
private theorem box12112_28_gram1050_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1050_run0 0 0 3 6 (91526551771896) true = box12112_28_gram1050_right := by decide +kernel

private def box12112_28_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1050_left.bind (run row12112Orientation.signs 11 0x32877283726372857683756386328265768386326532))).map Grid.toRows)
private def box12112_28_gram1051_run0 : Option (Grid 12) := box12112_28_gram1051_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1051_run0_eq : (box12112_28_gram1050_left.bind (run row12112Orientation.signs 11 0x32877283726372857683756386328265768386326532)) = box12112_28_gram1051_run0 := by decide +kernel

private theorem box12112_28_gram1051_run : box12112_28_gram1050_left.bind (run row12112Orientation.signs 11 0x32877283726372857683756386328265768386326532) = box12112_28_gram1051_run0 :=
  box12112_28_gram1051_run0_eq

def box12112_28_gram1051 : Tree 12 := .close 11 0x32877283726372857683756386328265768386326532
private theorem box12112_28_gram1051_checked : box12112_28_gram1051.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1050_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1051_run (by decide +kernel)

private def box12112_28_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1050_right.bind (run row12112Orientation.signs 13 0x32b77283b263b36272857563b2637263b3877683b873b3626532))).map Grid.toRows)
private def box12112_28_gram1052_run0 : Option (Grid 12) := box12112_28_gram1052_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1052_run0_eq : (box12112_28_gram1050_right.bind (run row12112Orientation.signs 13 0x32b77283b263b36272857563b2637263b3877683b873b3626532)) = box12112_28_gram1052_run0 := by decide +kernel

private theorem box12112_28_gram1052_run : box12112_28_gram1050_right.bind (run row12112Orientation.signs 13 0x32b77283b263b36272857563b2637263b3877683b873b3626532) = box12112_28_gram1052_run0 :=
  box12112_28_gram1052_run0_eq

def box12112_28_gram1052 : Tree 12 := .close 13 0x32b77283b263b36272857563b2637263b3877683b873b3626532
private theorem box12112_28_gram1052_checked : box12112_28_gram1052.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1050_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1052_run (by decide +kernel)

def box12112_28_gram1050 : Tree 12 := .split 1 0xb263 3 6 (91526551771896) box12112_28_gram1051 box12112_28_gram1052
private theorem box12112_28_gram1050_checked : box12112_28_gram1050.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1049_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1050_run box12112_28_gram1050_left_eq box12112_28_gram1050_right_eq box12112_28_gram1051_checked box12112_28_gram1052_checked

private def box12112_28_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1049_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_28_gram1053_run0 : Option (Grid 12) := box12112_28_gram1053_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1053_run0_eq : (box12112_28_gram1049_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_28_gram1053_run0 := by decide +kernel

private theorem box12112_28_gram1053_run : box12112_28_gram1049_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_28_gram1053_run0 :=
  box12112_28_gram1053_run0_eq

private def box12112_28_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1053_run0 0 0 3 6 (91526551771896) false).map Grid.toRows)
private def box12112_28_gram1053_left : Option (Grid 12) := box12112_28_gram1053_leftRows.map Grid.ofRows
private theorem box12112_28_gram1053_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1053_run0 0 0 3 6 (91526551771896) false = box12112_28_gram1053_left := by decide +kernel

private def box12112_28_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1053_run0 0 0 3 6 (91526551771896) true).map Grid.toRows)
private def box12112_28_gram1053_right : Option (Grid 12) := box12112_28_gram1053_rightRows.map Grid.ofRows
private theorem box12112_28_gram1053_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1053_run0 0 0 3 6 (91526551771896) true = box12112_28_gram1053_right := by decide +kernel

private def box12112_28_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1053_left.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_28_gram1054_run0 : Option (Grid 12) := box12112_28_gram1054_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1054_run0_eq : (box12112_28_gram1053_left.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_28_gram1054_run0 := by decide +kernel

private theorem box12112_28_gram1054_run : box12112_28_gram1053_left.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_28_gram1054_run0 :=
  box12112_28_gram1054_run0_eq

private def box12112_28_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1054_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram1054_left : Option (Grid 12) := box12112_28_gram1054_leftRows.map Grid.ofRows
private theorem box12112_28_gram1054_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1054_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram1054_left := by decide +kernel

private def box12112_28_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1054_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram1054_right : Option (Grid 12) := box12112_28_gram1054_rightRows.map Grid.ofRows
private theorem box12112_28_gram1054_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1054_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram1054_right := by decide +kernel

private theorem box12112_28_gram1055_run : box12112_28_gram1054_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1054_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1054_left

private def box12112_28_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1054_left 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram1055_left : Option (Grid 12) := box12112_28_gram1055_leftRows.map Grid.ofRows
private theorem box12112_28_gram1055_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1054_left 0 0 2 3 (76339006400543) false = box12112_28_gram1055_left := by decide +kernel

private def box12112_28_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1054_left 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram1055_right : Option (Grid 12) := box12112_28_gram1055_rightRows.map Grid.ofRows
private theorem box12112_28_gram1055_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1054_left 0 0 2 3 (76339006400543) true = box12112_28_gram1055_right := by decide +kernel

private def box12112_28_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1055_left.bind (run row12112Orientation.signs 9 0x9271b1629162927172857563726361322130))).map Grid.toRows)
private def box12112_28_gram1056_run0 : Option (Grid 12) := box12112_28_gram1056_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1056_run0_eq : (box12112_28_gram1055_left.bind (run row12112Orientation.signs 9 0x9271b1629162927172857563726361322130)) = box12112_28_gram1056_run0 := by decide +kernel

private theorem box12112_28_gram1056_run : box12112_28_gram1055_left.bind (run row12112Orientation.signs 9 0x9271b1629162927172857563726361322130) = box12112_28_gram1056_run0 :=
  box12112_28_gram1056_run0_eq

private def box12112_28_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1056_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram1056_left : Option (Grid 12) := box12112_28_gram1056_leftRows.map Grid.ofRows
private theorem box12112_28_gram1056_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1056_run0 0 0 3 6 (79764736570182) false = box12112_28_gram1056_left := by decide +kernel

private def box12112_28_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1056_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram1056_right : Option (Grid 12) := box12112_28_gram1056_rightRows.map Grid.ofRows
private theorem box12112_28_gram1056_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1056_run0 0 0 3 6 (79764736570182) true = box12112_28_gram1056_right := by decide +kernel

private def box12112_28_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1056_left.bind (run row12112Orientation.signs 32 0xb142b432b132428184314321429692864391648193b6b9768465b37293628632813286738173b263b372763271327283b263b37272857563b263726376838163916265326132))).map Grid.toRows)
private def box12112_28_gram1057_run0 : Option (Grid 12) := box12112_28_gram1057_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1057_run0_eq : (box12112_28_gram1056_left.bind (run row12112Orientation.signs 32 0xb142b432b132428184314321429692864391648193b6b9768465b37293628632813286738173b263b372763271327283b263b37272857563b263726376838163916265326132)) = box12112_28_gram1057_run0 := by decide +kernel

private def box12112_28_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1057_run0.bind (run row12112Orientation.signs 3 0xb142b432b132))).map Grid.toRows)
private def box12112_28_gram1057_run32 : Option (Grid 12) := box12112_28_gram1057_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1057_run32_eq : (box12112_28_gram1057_run0.bind (run row12112Orientation.signs 3 0xb142b432b132)) = box12112_28_gram1057_run32 := by decide +kernel

private theorem box12112_28_gram1057_run : box12112_28_gram1056_left.bind (run row12112Orientation.signs 35 0xb142b432b132428184314321429692864391648193b6b9768465b37293628632813286738173b263b372763271327283b263b37272857563b263726376838163916265326132) = box12112_28_gram1057_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb142b432b132428184314321429692864391648193b6b9768465b37293628632813286738173b263b372763271327283b263b37272857563b263726376838163916265326132 box12112_28_gram1057_run0_eq (box12112_28_gram1057_run32_eq)

def box12112_28_gram1057 : Tree 12 := .close 35 0xb142b432b132428184314321429692864391648193b6b9768465b37293628632813286738173b263b372763271327283b263b37272857563b263726376838163916265326132
private theorem box12112_28_gram1057_checked : box12112_28_gram1057.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1056_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1057_run (by decide +kernel)

private def box12112_28_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1056_right.bind (run row12112Orientation.signs 32 0xb194b493b96343b2b372b3629362b432b1324391429793b6b986928632866382b372b3629362b83286327465867392738273b2637582b372b362936276327283b2637263b38772857683b8637563916265326132))).map Grid.toRows)
private def box12112_28_gram1058_run0 : Option (Grid 12) := box12112_28_gram1058_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1058_run0_eq : (box12112_28_gram1056_right.bind (run row12112Orientation.signs 32 0xb194b493b96343b2b372b3629362b432b1324391429793b6b986928632866382b372b3629362b83286327465867392738273b2637582b372b362936276327283b2637263b38772857683b8637563916265326132)) = box12112_28_gram1058_run0 := by decide +kernel

private def box12112_28_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1058_run0.bind (run row12112Orientation.signs 10 0xb194b493b96343b2b372b3629362b432b1324391))).map Grid.toRows)
private def box12112_28_gram1058_run32 : Option (Grid 12) := box12112_28_gram1058_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1058_run32_eq : (box12112_28_gram1058_run0.bind (run row12112Orientation.signs 10 0xb194b493b96343b2b372b3629362b432b1324391)) = box12112_28_gram1058_run32 := by decide +kernel

private theorem box12112_28_gram1058_run : box12112_28_gram1056_right.bind (run row12112Orientation.signs 42 0xb194b493b96343b2b372b3629362b432b1324391429793b6b986928632866382b372b3629362b83286327465867392738273b2637582b372b362936276327283b2637263b38772857683b8637563916265326132) = box12112_28_gram1058_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb194b493b96343b2b372b3629362b432b1324391429793b6b986928632866382b372b3629362b83286327465867392738273b2637582b372b362936276327283b2637263b38772857683b8637563916265326132 box12112_28_gram1058_run0_eq (box12112_28_gram1058_run32_eq)

def box12112_28_gram1058 : Tree 12 := .close 42 0xb194b493b96343b2b372b3629362b432b1324391429793b6b986928632866382b372b3629362b83286327465867392738273b2637582b372b362936276327283b2637263b38772857683b8637563916265326132
private theorem box12112_28_gram1058_checked : box12112_28_gram1058.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1056_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1058_run (by decide +kernel)

def box12112_28_gram1056 : Tree 12 := .split 9 0x9271b1629162927172857563726361322130 3 6 (79764736570182) box12112_28_gram1057 box12112_28_gram1058
private theorem box12112_28_gram1056_checked : box12112_28_gram1056.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1055_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1056_run box12112_28_gram1056_left_eq box12112_28_gram1056_right_eq box12112_28_gram1057_checked box12112_28_gram1058_checked

private def box12112_28_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1055_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253613251322130))).map Grid.toRows)
private def box12112_28_gram1059_run0 : Option (Grid 12) := box12112_28_gram1059_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1059_run0_eq : (box12112_28_gram1055_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253613251322130)) = box12112_28_gram1059_run0 := by decide +kernel

private theorem box12112_28_gram1059_run : box12112_28_gram1055_right.bind (run row12112Orientation.signs 10 0x9271b160728575637263b0634253613251322130) = box12112_28_gram1059_run0 :=
  box12112_28_gram1059_run0_eq

private def box12112_28_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1059_run0 0 0 3 6 (79764736570182) false).map Grid.toRows)
private def box12112_28_gram1059_left : Option (Grid 12) := box12112_28_gram1059_leftRows.map Grid.ofRows
private theorem box12112_28_gram1059_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1059_run0 0 0 3 6 (79764736570182) false = box12112_28_gram1059_left := by decide +kernel

private def box12112_28_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1059_run0 0 0 3 6 (79764736570182) true).map Grid.toRows)
private def box12112_28_gram1059_right : Option (Grid 12) := box12112_28_gram1059_rightRows.map Grid.ofRows
private theorem box12112_28_gram1059_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1059_run0 0 0 3 6 (79764736570182) true = box12112_28_gram1059_right := by decide +kernel

private def box12112_28_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1059_left.bind (run row12112Orientation.signs 10 0x4031752172634391b3877683b863936291626132))).map Grid.toRows)
private def box12112_28_gram1060_run0 : Option (Grid 12) := box12112_28_gram1060_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1060_run0_eq : (box12112_28_gram1059_left.bind (run row12112Orientation.signs 10 0x4031752172634391b3877683b863936291626132)) = box12112_28_gram1060_run0 := by decide +kernel

private theorem box12112_28_gram1060_run : box12112_28_gram1059_left.bind (run row12112Orientation.signs 10 0x4031752172634391b3877683b863936291626132) = box12112_28_gram1060_run0 :=
  box12112_28_gram1060_run0_eq

private def box12112_28_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1060_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1060_left : Option (Grid 12) := box12112_28_gram1060_leftRows.map Grid.ofRows
private theorem box12112_28_gram1060_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1060_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1060_left := by decide +kernel

private def box12112_28_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1060_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1060_right : Option (Grid 12) := box12112_28_gram1060_rightRows.map Grid.ofRows
private theorem box12112_28_gram1060_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1060_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1060_right := by decide +kernel

private def box12112_28_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1060_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b3727285b263752172857283))).map Grid.toRows)
private def box12112_28_gram1061_run0 : Option (Grid 12) := box12112_28_gram1061_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1061_run0_eq : (box12112_28_gram1060_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b3727285b263752172857283)) = box12112_28_gram1061_run0 := by decide +kernel

private theorem box12112_28_gram1061_run : box12112_28_gram1060_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b3727285b263752172857283) = box12112_28_gram1061_run0 :=
  box12112_28_gram1061_run0_eq

private def box12112_28_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1061_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1061_left : Option (Grid 12) := box12112_28_gram1061_leftRows.map Grid.ofRows
private theorem box12112_28_gram1061_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1061_run0 0 0 2 3 (84265780424182) false = box12112_28_gram1061_left := by decide +kernel

private def box12112_28_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1061_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1061_right : Option (Grid 12) := box12112_28_gram1061_rightRows.map Grid.ofRows
private theorem box12112_28_gram1061_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1061_run0 0 0 2 3 (84265780424182) true = box12112_28_gram1061_right := by decide +kernel

private def box12112_28_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1061_left.bind (run row12112Orientation.signs 32 0x71b2b142b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b372403143217285b263b372439192617521421072837183b263b37291628152653281326132513260322130))).map Grid.toRows)
private def box12112_28_gram1062_run0 : Option (Grid 12) := box12112_28_gram1062_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1062_run0_eq : (box12112_28_gram1061_left.bind (run row12112Orientation.signs 32 0x71b2b142b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b372403143217285b263b372439192617521421072837183b263b37291628152653281326132513260322130)) = box12112_28_gram1062_run0 := by decide +kernel

private def box12112_28_gram1062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1062_run0.bind (run row12112Orientation.signs 9 0x71b2b142b4324251b241b4214321423054ba))).map Grid.toRows)
private def box12112_28_gram1062_run32 : Option (Grid 12) := box12112_28_gram1062_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1062_run32_eq : (box12112_28_gram1062_run0.bind (run row12112Orientation.signs 9 0x71b2b142b4324251b241b4214321423054ba)) = box12112_28_gram1062_run32 := by decide +kernel

private theorem box12112_28_gram1062_run : box12112_28_gram1061_left.bind (run row12112Orientation.signs 41 0x71b2b142b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b372403143217285b263b372439192617521421072837183b263b37291628152653281326132513260322130) = box12112_28_gram1062_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x71b2b142b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b372403143217285b263b372439192617521421072837183b263b37291628152653281326132513260322130 box12112_28_gram1062_run0_eq (box12112_28_gram1062_run32_eq)

def box12112_28_gram1062 : Tree 12 := .close 41 0x71b2b142b4324251b241b4214321423054ba4296b563b172b43240314321643042304210b263b372403143217285b263b372439192617521421072837183b263b37291628152653281326132513260322130
private theorem box12112_28_gram1062_checked : box12112_28_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1061_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1062_run (by decide +kernel)

private def box12112_28_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1061_right.bind (run row12112Orientation.signs 28 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b37293625132603292712130))).map Grid.toRows)
private def box12112_28_gram1063_run0 : Option (Grid 12) := box12112_28_gram1063_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1063_run0_eq : (box12112_28_gram1061_right.bind (run row12112Orientation.signs 28 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b37293625132603292712130)) = box12112_28_gram1063_run0 := by decide +kernel

private theorem box12112_28_gram1063_run : box12112_28_gram1061_right.bind (run row12112Orientation.signs 28 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b37293625132603292712130) = box12112_28_gram1063_run0 :=
  box12112_28_gram1063_run0_eq

def box12112_28_gram1063 : Tree 12 := .close 28 0xb241b4214263b172b432432164304230b2634063b372403143217285b263b37243914251752142107283b263b37293625132603292712130
private theorem box12112_28_gram1063_checked : box12112_28_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1061_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1063_run (by decide +kernel)

def box12112_28_gram1061 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b3727285b263752172857283 2 3 (84265780424182) box12112_28_gram1062 box12112_28_gram1063
private theorem box12112_28_gram1061_checked : box12112_28_gram1061.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1060_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1061_run box12112_28_gram1061_left_eq box12112_28_gram1061_right_eq box12112_28_gram1062_checked box12112_28_gram1063_checked

private def box12112_28_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1060_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_28_gram1064_run0 : Option (Grid 12) := box12112_28_gram1064_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1064_run0_eq : (box12112_28_gram1060_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_28_gram1064_run0 := by decide +kernel

private theorem box12112_28_gram1064_run : box12112_28_gram1060_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_28_gram1064_run0 :=
  box12112_28_gram1064_run0_eq

private def box12112_28_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1064_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1064_left : Option (Grid 12) := box12112_28_gram1064_leftRows.map Grid.ofRows
private theorem box12112_28_gram1064_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1064_run0 0 0 2 3 (84265780424182) false = box12112_28_gram1064_left := by decide +kernel

private def box12112_28_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1064_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1064_right : Option (Grid 12) := box12112_28_gram1064_rightRows.map Grid.ofRows
private theorem box12112_28_gram1064_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1064_run0 0 0 2 3 (84265780424182) true = box12112_28_gram1064_right := by decide +kernel

private def box12112_28_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1064_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172653271325132728372635382916261322130))).map Grid.toRows)
private def box12112_28_gram1065_run0 : Option (Grid 12) := box12112_28_gram1065_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1065_run0_eq : (box12112_28_gram1064_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172653271325132728372635382916261322130)) = box12112_28_gram1065_run0 := by decide +kernel

private theorem box12112_28_gram1065_run : box12112_28_gram1064_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172653271325132728372635382916261322130) = box12112_28_gram1065_run0 :=
  box12112_28_gram1065_run0_eq

def box12112_28_gram1065 : Tree 12 := .close 14 0xb1a5a194b563b372b172653271325132728372635382916261322130
private theorem box12112_28_gram1065_checked : box12112_28_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1064_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1065_run (by decide +kernel)

private def box12112_28_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1064_right.bind (run row12112Orientation.signs 32 0x21858173217371b28162b142b4324261432164304230b1a4a1946194b26342634063b3724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372916261325132603275212130))).map Grid.toRows)
private def box12112_28_gram1066_run0 : Option (Grid 12) := box12112_28_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1066_run0_eq : (box12112_28_gram1064_right.bind (run row12112Orientation.signs 32 0x21858173217371b28162b142b4324261432164304230b1a4a1946194b26342634063b3724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372916261325132603275212130)) = box12112_28_gram1066_run0 := by decide +kernel

private def box12112_28_gram1066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1066_run0.bind (run row12112Orientation.signs 12 0x21858173217371b28162b142b4324261432164304230b1a4))).map Grid.toRows)
private def box12112_28_gram1066_run32 : Option (Grid 12) := box12112_28_gram1066_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1066_run32_eq : (box12112_28_gram1066_run0.bind (run row12112Orientation.signs 12 0x21858173217371b28162b142b4324261432164304230b1a4)) = box12112_28_gram1066_run32 := by decide +kernel

private theorem box12112_28_gram1066_run : box12112_28_gram1064_right.bind (run row12112Orientation.signs 44 0x21858173217371b28162b142b4324261432164304230b1a4a1946194b26342634063b3724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372916261325132603275212130) = box12112_28_gram1066_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21858173217371b28162b142b4324261432164304230b1a4a1946194b26342634063b3724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372916261325132603275212130 box12112_28_gram1066_run0_eq (box12112_28_gram1066_run32_eq)

def box12112_28_gram1066 : Tree 12 := .close 44 0x21858173217371b28162b142b4324261432164304230b1a4a1946194b26342634063b3724031432164304230b2634063b372403143217285b263b37243914251752142107285b2637263b372916261325132603275212130
private theorem box12112_28_gram1066_checked : box12112_28_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1064_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1066_run (by decide +kernel)

def box12112_28_gram1064 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (84265780424182) box12112_28_gram1065 box12112_28_gram1066
private theorem box12112_28_gram1064_checked : box12112_28_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1060_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1064_run box12112_28_gram1064_left_eq box12112_28_gram1064_right_eq box12112_28_gram1065_checked box12112_28_gram1066_checked

def box12112_28_gram1060 : Tree 12 := .split 10 0x4031752172634391b3877683b863936291626132 2 8 (-107688636678230) box12112_28_gram1061 box12112_28_gram1064
private theorem box12112_28_gram1060_checked : box12112_28_gram1060.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1059_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1060_run box12112_28_gram1060_left_eq box12112_28_gram1060_right_eq box12112_28_gram1061_checked box12112_28_gram1064_checked

private def box12112_28_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1059_right.bind (run row12112Orientation.signs 24 0xb263b3724210b263b3724031b263b37243917285b263b37293629271752172857563b263726376839162653261326032))).map Grid.toRows)
private def box12112_28_gram1067_run0 : Option (Grid 12) := box12112_28_gram1067_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1067_run0_eq : (box12112_28_gram1059_right.bind (run row12112Orientation.signs 24 0xb263b3724210b263b3724031b263b37243917285b263b37293629271752172857563b263726376839162653261326032)) = box12112_28_gram1067_run0 := by decide +kernel

private theorem box12112_28_gram1067_run : box12112_28_gram1059_right.bind (run row12112Orientation.signs 24 0xb263b3724210b263b3724031b263b37243917285b263b37293629271752172857563b263726376839162653261326032) = box12112_28_gram1067_run0 :=
  box12112_28_gram1067_run0_eq

private def box12112_28_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1067_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1067_left : Option (Grid 12) := box12112_28_gram1067_leftRows.map Grid.ofRows
private theorem box12112_28_gram1067_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1067_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1067_left := by decide +kernel

private def box12112_28_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1067_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1067_right : Option (Grid 12) := box12112_28_gram1067_rightRows.map Grid.ofRows
private theorem box12112_28_gram1067_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1067_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1067_right := by decide +kernel

private def box12112_28_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1067_left.bind (run row12112Orientation.signs 3 0x7285b263b372))).map Grid.toRows)
private def box12112_28_gram1068_run0 : Option (Grid 12) := box12112_28_gram1068_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1068_run0_eq : (box12112_28_gram1067_left.bind (run row12112Orientation.signs 3 0x7285b263b372)) = box12112_28_gram1068_run0 := by decide +kernel

private theorem box12112_28_gram1068_run : box12112_28_gram1067_left.bind (run row12112Orientation.signs 3 0x7285b263b372) = box12112_28_gram1068_run0 :=
  box12112_28_gram1068_run0_eq

private def box12112_28_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1068_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1068_left : Option (Grid 12) := box12112_28_gram1068_leftRows.map Grid.ofRows
private theorem box12112_28_gram1068_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1068_run0 0 0 2 3 (84265780424182) false = box12112_28_gram1068_left := by decide +kernel

private def box12112_28_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1068_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1068_right : Option (Grid 12) := box12112_28_gram1068_rightRows.map Grid.ofRows
private theorem box12112_28_gram1068_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1068_run0 0 0 2 3 (84265780424182) true = box12112_28_gram1068_right := by decide +kernel

private def box12112_28_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1068_left.bind (run row12112Orientation.signs 32 0x217371b2b142b4324251b241b4214321423054ba4296b563b372b172b432403143216430423042107183b26372638163b3728152653251326032403143212130))).map Grid.toRows)
private def box12112_28_gram1069_run0 : Option (Grid 12) := box12112_28_gram1069_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1069_run0_eq : (box12112_28_gram1068_left.bind (run row12112Orientation.signs 32 0x217371b2b142b4324251b241b4214321423054ba4296b563b372b172b432403143216430423042107183b26372638163b3728152653251326032403143212130)) = box12112_28_gram1069_run0 := by decide +kernel

private theorem box12112_28_gram1069_run : box12112_28_gram1068_left.bind (run row12112Orientation.signs 32 0x217371b2b142b4324251b241b4214321423054ba4296b563b372b172b432403143216430423042107183b26372638163b3728152653251326032403143212130) = box12112_28_gram1069_run0 :=
  box12112_28_gram1069_run0_eq

def box12112_28_gram1069 : Tree 12 := .close 32 0x217371b2b142b4324251b241b4214321423054ba4296b563b372b172b432403143216430423042107183b26372638163b3728152653251326032403143212130
private theorem box12112_28_gram1069_checked : box12112_28_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1068_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1069_run (by decide +kernel)

private def box12112_28_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1068_right.bind (run row12112Orientation.signs 21 0xb172b142b241b42142304296b172b4324031432164304230b263b3724031432142107283425360322130))).map Grid.toRows)
private def box12112_28_gram1070_run0 : Option (Grid 12) := box12112_28_gram1070_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1070_run0_eq : (box12112_28_gram1068_right.bind (run row12112Orientation.signs 21 0xb172b142b241b42142304296b172b4324031432164304230b263b3724031432142107283425360322130)) = box12112_28_gram1070_run0 := by decide +kernel

private theorem box12112_28_gram1070_run : box12112_28_gram1068_right.bind (run row12112Orientation.signs 21 0xb172b142b241b42142304296b172b4324031432164304230b263b3724031432142107283425360322130) = box12112_28_gram1070_run0 :=
  box12112_28_gram1070_run0_eq

def box12112_28_gram1070 : Tree 12 := .close 21 0xb172b142b241b42142304296b172b4324031432164304230b263b3724031432142107283425360322130
private theorem box12112_28_gram1070_checked : box12112_28_gram1070.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1068_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1070_run (by decide +kernel)

def box12112_28_gram1068 : Tree 12 := .split 3 0x7285b263b372 2 3 (84265780424182) box12112_28_gram1069 box12112_28_gram1070
private theorem box12112_28_gram1068_checked : box12112_28_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1067_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1068_run box12112_28_gram1068_left_eq box12112_28_gram1068_right_eq box12112_28_gram1069_checked box12112_28_gram1070_checked

private def box12112_28_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1067_right.bind (run row12112Orientation.signs 32 0x21b66194b2749174916472b342b3b183b873426374b243b2b372b172b342b432b241b42174214321643042307483b263426340638453b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372))).map Grid.toRows)
private def box12112_28_gram1071_run0 : Option (Grid 12) := box12112_28_gram1071_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1071_run0_eq : (box12112_28_gram1067_right.bind (run row12112Orientation.signs 32 0x21b66194b2749174916472b342b3b183b873426374b243b2b372b172b342b432b241b42174214321643042307483b263426340638453b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372)) = box12112_28_gram1071_run0 := by decide +kernel

private def box12112_28_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1071_run0.bind (run row12112Orientation.signs 17 0x21b66194b2749174916472b342b3b183b873426374b243b2b372b172b342b432b241))).map Grid.toRows)
private def box12112_28_gram1071_run32 : Option (Grid 12) := box12112_28_gram1071_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1071_run32_eq : (box12112_28_gram1071_run0.bind (run row12112Orientation.signs 17 0x21b66194b2749174916472b342b3b183b873426374b243b2b372b172b342b432b241)) = box12112_28_gram1071_run32 := by decide +kernel

private theorem box12112_28_gram1071_run : box12112_28_gram1067_right.bind (run row12112Orientation.signs 49 0x21b66194b2749174916472b342b3b183b873426374b243b2b372b172b342b432b241b42174214321643042307483b263426340638453b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372) = box12112_28_gram1071_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x21b66194b2749174916472b342b3b183b873426374b243b2b372b172b342b432b241b42174214321643042307483b263426340638453b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372 box12112_28_gram1071_run0_eq (box12112_28_gram1071_run32_eq)

def box12112_28_gram1071 : Tree 12 := .close 49 0x21b66194b2749174916472b342b3b183b873426374b243b2b372b172b342b432b241b42174214321643042307483b263426340638453b372b172b4324031432142304296b263b37240314321643042304210b263b3724031432172854285b263b372
private theorem box12112_28_gram1071_checked : box12112_28_gram1071.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1067_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1071_run (by decide +kernel)

def box12112_28_gram1067 : Tree 12 := .split 24 0xb263b3724210b263b3724031b263b37243917285b263b37293629271752172857563b263726376839162653261326032 2 8 (-107688636678230) box12112_28_gram1068 box12112_28_gram1071
private theorem box12112_28_gram1067_checked : box12112_28_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1059_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1067_run box12112_28_gram1067_left_eq box12112_28_gram1067_right_eq box12112_28_gram1068_checked box12112_28_gram1071_checked

def box12112_28_gram1059 : Tree 12 := .split 10 0x9271b160728575637263b0634253613251322130 3 6 (79764736570182) box12112_28_gram1060 box12112_28_gram1067
private theorem box12112_28_gram1059_checked : box12112_28_gram1059.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1055_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1059_run box12112_28_gram1059_left_eq box12112_28_gram1059_right_eq box12112_28_gram1060_checked box12112_28_gram1067_checked

def box12112_28_gram1055 : Tree 12 := .split 0 0x0 2 3 (76339006400543) box12112_28_gram1056 box12112_28_gram1059
private theorem box12112_28_gram1055_checked : box12112_28_gram1055.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1054_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1055_run box12112_28_gram1055_left_eq box12112_28_gram1055_right_eq box12112_28_gram1056_checked box12112_28_gram1059_checked

private theorem box12112_28_gram1072_run : box12112_28_gram1054_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1054_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1054_right

private def box12112_28_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1054_right 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram1072_left : Option (Grid 12) := box12112_28_gram1072_leftRows.map Grid.ofRows
private theorem box12112_28_gram1072_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1054_right 0 0 2 3 (76339006400543) false = box12112_28_gram1072_left := by decide +kernel

private def box12112_28_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1054_right 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram1072_right : Option (Grid 12) := box12112_28_gram1072_rightRows.map Grid.ofRows
private theorem box12112_28_gram1072_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1054_right 0 0 2 3 (76339006400543) true = box12112_28_gram1072_right := by decide +kernel

private def box12112_28_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1072_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_28_gram1073_run0 : Option (Grid 12) := box12112_28_gram1073_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1073_run0_eq : (box12112_28_gram1072_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_28_gram1073_run0 := by decide +kernel

private theorem box12112_28_gram1073_run : box12112_28_gram1072_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_28_gram1073_run0 :=
  box12112_28_gram1073_run0_eq

def box12112_28_gram1073 : Tree 12 := .close 3 0x865286326532
private theorem box12112_28_gram1073_checked : box12112_28_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1072_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1073_run (by decide +kernel)

private def box12112_28_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1072_right.bind (run row12112Orientation.signs 6 0x218381628652863261322130))).map Grid.toRows)
private def box12112_28_gram1074_run0 : Option (Grid 12) := box12112_28_gram1074_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1074_run0_eq : (box12112_28_gram1072_right.bind (run row12112Orientation.signs 6 0x218381628652863261322130)) = box12112_28_gram1074_run0 := by decide +kernel

private theorem box12112_28_gram1074_run : box12112_28_gram1072_right.bind (run row12112Orientation.signs 6 0x218381628652863261322130) = box12112_28_gram1074_run0 :=
  box12112_28_gram1074_run0_eq

def box12112_28_gram1074 : Tree 12 := .close 6 0x218381628652863261322130
private theorem box12112_28_gram1074_checked : box12112_28_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1072_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1074_run (by decide +kernel)

def box12112_28_gram1072 : Tree 12 := .split 0 0x0 2 3 (76339006400543) box12112_28_gram1073 box12112_28_gram1074
private theorem box12112_28_gram1072_checked : box12112_28_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1054_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1072_run box12112_28_gram1072_left_eq box12112_28_gram1072_right_eq box12112_28_gram1073_checked box12112_28_gram1074_checked

def box12112_28_gram1054 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-96415740332584) box12112_28_gram1055 box12112_28_gram1072
private theorem box12112_28_gram1054_checked : box12112_28_gram1054.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1053_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1054_run box12112_28_gram1054_left_eq box12112_28_gram1054_right_eq box12112_28_gram1055_checked box12112_28_gram1072_checked

private def box12112_28_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1053_right.bind (run row12112Orientation.signs 8 0x75635120768381635063653261326032))).map Grid.toRows)
private def box12112_28_gram1075_run0 : Option (Grid 12) := box12112_28_gram1075_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1075_run0_eq : (box12112_28_gram1053_right.bind (run row12112Orientation.signs 8 0x75635120768381635063653261326032)) = box12112_28_gram1075_run0 := by decide +kernel

private theorem box12112_28_gram1075_run : box12112_28_gram1053_right.bind (run row12112Orientation.signs 8 0x75635120768381635063653261326032) = box12112_28_gram1075_run0 :=
  box12112_28_gram1075_run0_eq

private def box12112_28_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1075_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram1075_left : Option (Grid 12) := box12112_28_gram1075_leftRows.map Grid.ofRows
private theorem box12112_28_gram1075_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1075_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram1075_left := by decide +kernel

private def box12112_28_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1075_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram1075_right : Option (Grid 12) := box12112_28_gram1075_rightRows.map Grid.ofRows
private theorem box12112_28_gram1075_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1075_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram1075_right := by decide +kernel

private def box12112_28_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1075_left.bind (run row12112Orientation.signs 4 0x5186867376327285))).map Grid.toRows)
private def box12112_28_gram1076_run0 : Option (Grid 12) := box12112_28_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1076_run0_eq : (box12112_28_gram1075_left.bind (run row12112Orientation.signs 4 0x5186867376327285)) = box12112_28_gram1076_run0 := by decide +kernel

private theorem box12112_28_gram1076_run : box12112_28_gram1075_left.bind (run row12112Orientation.signs 4 0x5186867376327285) = box12112_28_gram1076_run0 :=
  box12112_28_gram1076_run0_eq

private def box12112_28_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1076_run0 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram1076_left : Option (Grid 12) := box12112_28_gram1076_leftRows.map Grid.ofRows
private theorem box12112_28_gram1076_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1076_run0 0 0 2 3 (76339006400543) false = box12112_28_gram1076_left := by decide +kernel

private def box12112_28_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1076_run0 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram1076_right : Option (Grid 12) := box12112_28_gram1076_rightRows.map Grid.ofRows
private theorem box12112_28_gram1076_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1076_run0 0 0 2 3 (76339006400543) true = box12112_28_gram1076_right := by decide +kernel

private def box12112_28_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1076_left.bind (run row12112Orientation.signs 13 0x32b6b273b372b3627283b263b372b36272857563b26372636532))).map Grid.toRows)
private def box12112_28_gram1077_run0 : Option (Grid 12) := box12112_28_gram1077_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1077_run0_eq : (box12112_28_gram1076_left.bind (run row12112Orientation.signs 13 0x32b6b273b372b3627283b263b372b36272857563b26372636532)) = box12112_28_gram1077_run0 := by decide +kernel

private theorem box12112_28_gram1077_run : box12112_28_gram1076_left.bind (run row12112Orientation.signs 13 0x32b6b273b372b3627283b263b372b36272857563b26372636532) = box12112_28_gram1077_run0 :=
  box12112_28_gram1077_run0_eq

def box12112_28_gram1077 : Tree 12 := .close 13 0x32b6b273b372b3627283b263b372b36272857563b26372636532
private theorem box12112_28_gram1077_checked : box12112_28_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1076_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1077_run (by decide +kernel)

private def box12112_28_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1076_right.bind (run row12112Orientation.signs 7 0x9271b1207263b063425351322130))).map Grid.toRows)
private def box12112_28_gram1078_run0 : Option (Grid 12) := box12112_28_gram1078_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1078_run0_eq : (box12112_28_gram1076_right.bind (run row12112Orientation.signs 7 0x9271b1207263b063425351322130)) = box12112_28_gram1078_run0 := by decide +kernel

private theorem box12112_28_gram1078_run : box12112_28_gram1076_right.bind (run row12112Orientation.signs 7 0x9271b1207263b063425351322130) = box12112_28_gram1078_run0 :=
  box12112_28_gram1078_run0_eq

private def box12112_28_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1078_run0 0 0 3 6 (103288366973610) false).map Grid.toRows)
private def box12112_28_gram1078_left : Option (Grid 12) := box12112_28_gram1078_leftRows.map Grid.ofRows
private theorem box12112_28_gram1078_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1078_run0 0 0 3 6 (103288366973610) false = box12112_28_gram1078_left := by decide +kernel

private def box12112_28_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1078_run0 0 0 3 6 (103288366973610) true).map Grid.toRows)
private def box12112_28_gram1078_right : Option (Grid 12) := box12112_28_gram1078_rightRows.map Grid.ofRows
private theorem box12112_28_gram1078_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1078_run0 0 0 3 6 (103288366973610) true = box12112_28_gram1078_right := by decide +kernel

private def box12112_28_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1078_left.bind (run row12112Orientation.signs 14 0x4210b263b372403172857563b2637263439176839362916261326032))).map Grid.toRows)
private def box12112_28_gram1079_run0 : Option (Grid 12) := box12112_28_gram1079_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1079_run0_eq : (box12112_28_gram1078_left.bind (run row12112Orientation.signs 14 0x4210b263b372403172857563b2637263439176839362916261326032)) = box12112_28_gram1079_run0 := by decide +kernel

private theorem box12112_28_gram1079_run : box12112_28_gram1078_left.bind (run row12112Orientation.signs 14 0x4210b263b372403172857563b2637263439176839362916261326032) = box12112_28_gram1079_run0 :=
  box12112_28_gram1079_run0_eq

private def box12112_28_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1079_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1079_left : Option (Grid 12) := box12112_28_gram1079_leftRows.map Grid.ofRows
private theorem box12112_28_gram1079_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1079_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram1079_left := by decide +kernel

private def box12112_28_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1079_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1079_right : Option (Grid 12) := box12112_28_gram1079_rightRows.map Grid.ofRows
private theorem box12112_28_gram1079_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1079_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram1079_right := by decide +kernel

private def box12112_28_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1079_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b24164304296b1724031b4214321643042304296b263b372b172b43240314321643042304296b263b372b3624031432164304210b263b37240314321b263b3724391936292717285))).map Grid.toRows)
private def box12112_28_gram1080_run0 : Option (Grid 12) := box12112_28_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1080_run0_eq : (box12112_28_gram1079_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b24164304296b1724031b4214321643042304296b263b372b172b43240314321643042304296b263b372b3624031432164304210b263b37240314321b263b3724391936292717285)) = box12112_28_gram1080_run0 := by decide +kernel

private def box12112_28_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1080_run0.bind (run row12112Orientation.signs 8 0xb241b4214296b172b24164304296b172))).map Grid.toRows)
private def box12112_28_gram1080_run32 : Option (Grid 12) := box12112_28_gram1080_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1080_run32_eq : (box12112_28_gram1080_run0.bind (run row12112Orientation.signs 8 0xb241b4214296b172b24164304296b172)) = box12112_28_gram1080_run32 := by decide +kernel

private theorem box12112_28_gram1080_run : box12112_28_gram1079_left.bind (run row12112Orientation.signs 40 0xb241b4214296b172b24164304296b1724031b4214321643042304296b263b372b172b43240314321643042304296b263b372b3624031432164304210b263b37240314321b263b3724391936292717285) = box12112_28_gram1080_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb241b4214296b172b24164304296b1724031b4214321643042304296b263b372b172b43240314321643042304296b263b372b3624031432164304210b263b37240314321b263b3724391936292717285 box12112_28_gram1080_run0_eq (box12112_28_gram1080_run32_eq)

def box12112_28_gram1080 : Tree 12 := .close 40 0xb241b4214296b172b24164304296b1724031b4214321643042304296b263b372b172b43240314321643042304296b263b372b3624031432164304210b263b37240314321b263b3724391936292717285
private theorem box12112_28_gram1080_checked : box12112_28_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1079_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1080_run (by decide +kernel)

private def box12112_28_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1079_right.bind (run row12112Orientation.signs 32 0xb2414285847374b243b2b372b172b241b421432142304296b172403143216430423042967483b263b372b362b43240314321643042304210b263b372b3624031432172854285b263b372))).map Grid.toRows)
private def box12112_28_gram1081_run0 : Option (Grid 12) := box12112_28_gram1081_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1081_run0_eq : (box12112_28_gram1079_right.bind (run row12112Orientation.signs 32 0xb2414285847374b243b2b372b172b241b421432142304296b172403143216430423042967483b263b372b362b43240314321643042304210b263b372b3624031432172854285b263b372)) = box12112_28_gram1081_run0 := by decide +kernel

private def box12112_28_gram1081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1081_run0.bind (run row12112Orientation.signs 5 0xb2414285847374b243b2))).map Grid.toRows)
private def box12112_28_gram1081_run32 : Option (Grid 12) := box12112_28_gram1081_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1081_run32_eq : (box12112_28_gram1081_run0.bind (run row12112Orientation.signs 5 0xb2414285847374b243b2)) = box12112_28_gram1081_run32 := by decide +kernel

private theorem box12112_28_gram1081_run : box12112_28_gram1079_right.bind (run row12112Orientation.signs 37 0xb2414285847374b243b2b372b172b241b421432142304296b172403143216430423042967483b263b372b362b43240314321643042304210b263b372b3624031432172854285b263b372) = box12112_28_gram1081_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb2414285847374b243b2b372b172b241b421432142304296b172403143216430423042967483b263b372b362b43240314321643042304210b263b372b3624031432172854285b263b372 box12112_28_gram1081_run0_eq (box12112_28_gram1081_run32_eq)

def box12112_28_gram1081 : Tree 12 := .close 37 0xb2414285847374b243b2b372b172b241b421432142304296b172403143216430423042967483b263b372b362b43240314321643042304210b263b372b3624031432172854285b263b372
private theorem box12112_28_gram1081_checked : box12112_28_gram1081.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1079_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1081_run (by decide +kernel)

def box12112_28_gram1079 : Tree 12 := .split 14 0x4210b263b372403172857563b2637263439176839362916261326032 2 8 (-107688636678230) box12112_28_gram1080 box12112_28_gram1081
private theorem box12112_28_gram1079_checked : box12112_28_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1078_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1079_run box12112_28_gram1079_left_eq box12112_28_gram1079_right_eq box12112_28_gram1080_checked box12112_28_gram1081_checked

private def box12112_28_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1078_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b263b372b3624210b263b372b36240314391b263b372b36293629271b26372637063b38772857683b86375639162b0629062653261326032))).map Grid.toRows)
private def box12112_28_gram1082_run0 : Option (Grid 12) := box12112_28_gram1082_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1082_run0_eq : (box12112_28_gram1078_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b263b372b3624210b263b372b36240314391b263b372b36293629271b26372637063b38772857683b86375639162b0629062653261326032)) = box12112_28_gram1082_run0 := by decide +kernel

private def box12112_28_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1082_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_28_gram1082_run32 : Option (Grid 12) := box12112_28_gram1082_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1082_run32_eq : (box12112_28_gram1082_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_28_gram1082_run32 := by decide +kernel

private theorem box12112_28_gram1082_run : box12112_28_gram1078_right.bind (run row12112Orientation.signs 33 0xb263b372b362b263b372b263b372b3624210b263b372b36240314391b263b372b36293629271b26372637063b38772857683b86375639162b0629062653261326032) = box12112_28_gram1082_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b362b263b372b263b372b3624210b263b372b36240314391b263b372b36293629271b26372637063b38772857683b86375639162b0629062653261326032 box12112_28_gram1082_run0_eq (box12112_28_gram1082_run32_eq)

private def box12112_28_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1082_run32 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram1082_left : Option (Grid 12) := box12112_28_gram1082_leftRows.map Grid.ofRows
private theorem box12112_28_gram1082_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1082_run32 0 0 2 8 (-107688636678230) false = box12112_28_gram1082_left := by decide +kernel

private def box12112_28_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1082_run32 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram1082_right : Option (Grid 12) := box12112_28_gram1082_rightRows.map Grid.ofRows
private theorem box12112_28_gram1082_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1082_run32 0 0 2 8 (-107688636678230) true = box12112_28_gram1082_right := by decide +kernel

private def box12112_28_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1082_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b19442b164514251b421423054ba4296b453b982b582b172645140314321b9804230421054bab873b263b063b582b372b362b432b132403143214210b873b263b372b3624391403193b6b263b372b362439193b6b263b982b3727285b873))).map Grid.toRows)
private def box12112_28_gram1083_run0 : Option (Grid 12) := box12112_28_gram1083_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1083_run0_eq : (box12112_28_gram1082_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b19442b164514251b421423054ba4296b453b982b582b172645140314321b9804230421054bab873b263b063b582b372b362b432b132403143214210b873b263b372b3624391403193b6b263b372b362439193b6b263b982b3727285b873)) = box12112_28_gram1083_run0 := by decide +kernel

private def box12112_28_gram1083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1083_run0.bind (run row12112Orientation.signs 21 0xb172b14242b1b241b4214296b19442b164514251b421423054ba4296b453b982b582b172645140314321))).map Grid.toRows)
private def box12112_28_gram1083_run32 : Option (Grid 12) := box12112_28_gram1083_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1083_run32_eq : (box12112_28_gram1083_run0.bind (run row12112Orientation.signs 21 0xb172b14242b1b241b4214296b19442b164514251b421423054ba4296b453b982b582b172645140314321)) = box12112_28_gram1083_run32 := by decide +kernel

private theorem box12112_28_gram1083_run : box12112_28_gram1082_left.bind (run row12112Orientation.signs 53 0xb172b14242b1b241b4214296b19442b164514251b421423054ba4296b453b982b582b172645140314321b9804230421054bab873b263b063b582b372b362b432b132403143214210b873b263b372b3624391403193b6b263b372b362439193b6b263b982b3727285b873) = box12112_28_gram1083_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb172b14242b1b241b4214296b19442b164514251b421423054ba4296b453b982b582b172645140314321b9804230421054bab873b263b063b582b372b362b432b132403143214210b873b263b372b3624391403193b6b263b372b362439193b6b263b982b3727285b873 box12112_28_gram1083_run0_eq (box12112_28_gram1083_run32_eq)

def box12112_28_gram1083 : Tree 12 := .close 53 0xb172b14242b1b241b4214296b19442b164514251b421423054ba4296b453b982b582b172645140314321b9804230421054bab873b263b063b582b372b362b432b132403143214210b873b263b372b3624391403193b6b263b372b362439193b6b263b982b3727285b873
private theorem box12112_28_gram1083_checked : box12112_28_gram1083.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1082_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1083_run (by decide +kernel)

private def box12112_28_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1082_right.bind (run row12112Orientation.signs 32 0xb1545183817371b2b582b872b172b14242b1b241b421423054ba4296b194b982b582b1726451b5414031b4214321b9804230421054bab873b563b263b063b372b172b362b432b13292719071425140314321728542857183b2635182b372b36281628062))).map Grid.toRows)
private def box12112_28_gram1084_run0 : Option (Grid 12) := box12112_28_gram1084_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1084_run0_eq : (box12112_28_gram1082_right.bind (run row12112Orientation.signs 32 0xb1545183817371b2b582b872b172b14242b1b241b421423054ba4296b194b982b582b1726451b5414031b4214321b9804230421054bab873b563b263b063b372b172b362b432b13292719071425140314321728542857183b2635182b372b36281628062)) = box12112_28_gram1084_run0 := by decide +kernel

private def box12112_28_gram1084_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1084_run0.bind (run row12112Orientation.signs 18 0xb1545183817371b2b582b872b172b14242b1b241b421423054ba4296b194b982b582b172))).map Grid.toRows)
private def box12112_28_gram1084_run32 : Option (Grid 12) := box12112_28_gram1084_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1084_run32_eq : (box12112_28_gram1084_run0.bind (run row12112Orientation.signs 18 0xb1545183817371b2b582b872b172b14242b1b241b421423054ba4296b194b982b582b172)) = box12112_28_gram1084_run32 := by decide +kernel

private theorem box12112_28_gram1084_run : box12112_28_gram1082_right.bind (run row12112Orientation.signs 50 0xb1545183817371b2b582b872b172b14242b1b241b421423054ba4296b194b982b582b1726451b5414031b4214321b9804230421054bab873b563b263b063b372b172b362b432b13292719071425140314321728542857183b2635182b372b36281628062) = box12112_28_gram1084_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1545183817371b2b582b872b172b14242b1b241b421423054ba4296b194b982b582b1726451b5414031b4214321b9804230421054bab873b563b263b063b372b172b362b432b13292719071425140314321728542857183b2635182b372b36281628062 box12112_28_gram1084_run0_eq (box12112_28_gram1084_run32_eq)

def box12112_28_gram1084 : Tree 12 := .close 50 0xb1545183817371b2b582b872b172b14242b1b241b421423054ba4296b194b982b582b1726451b5414031b4214321b9804230421054bab873b563b263b063b372b172b362b432b13292719071425140314321728542857183b2635182b372b36281628062
private theorem box12112_28_gram1084_checked : box12112_28_gram1084.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1082_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1084_run (by decide +kernel)

def box12112_28_gram1082 : Tree 12 := .split 33 0xb263b372b362b263b372b263b372b3624210b263b372b36240314391b263b372b36293629271b26372637063b38772857683b86375639162b0629062653261326032 2 8 (-107688636678230) box12112_28_gram1083 box12112_28_gram1084
private theorem box12112_28_gram1082_checked : box12112_28_gram1082.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1078_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1082_run box12112_28_gram1082_left_eq box12112_28_gram1082_right_eq box12112_28_gram1083_checked box12112_28_gram1084_checked

def box12112_28_gram1078 : Tree 12 := .split 7 0x9271b1207263b063425351322130 3 6 (103288366973610) box12112_28_gram1079 box12112_28_gram1082
private theorem box12112_28_gram1078_checked : box12112_28_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1076_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1078_run box12112_28_gram1078_left_eq box12112_28_gram1078_right_eq box12112_28_gram1079_checked box12112_28_gram1082_checked

def box12112_28_gram1076 : Tree 12 := .split 4 0x5186867376327285 2 3 (76339006400543) box12112_28_gram1077 box12112_28_gram1078
private theorem box12112_28_gram1076_checked : box12112_28_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1075_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1076_run box12112_28_gram1076_left_eq box12112_28_gram1076_right_eq box12112_28_gram1077_checked box12112_28_gram1078_checked

private def box12112_28_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1075_right.bind (run row12112Orientation.signs 13 0x3210328772832183728072308130728570837063806286528632))).map Grid.toRows)
private def box12112_28_gram1085_run0 : Option (Grid 12) := box12112_28_gram1085_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1085_run0_eq : (box12112_28_gram1075_right.bind (run row12112Orientation.signs 13 0x3210328772832183728072308130728570837063806286528632)) = box12112_28_gram1085_run0 := by decide +kernel

private theorem box12112_28_gram1085_run : box12112_28_gram1075_right.bind (run row12112Orientation.signs 13 0x3210328772832183728072308130728570837063806286528632) = box12112_28_gram1085_run0 :=
  box12112_28_gram1085_run0_eq

def box12112_28_gram1085 : Tree 12 := .close 13 0x3210328772832183728072308130728570837063806286528632
private theorem box12112_28_gram1085_checked : box12112_28_gram1085.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1075_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1085_run (by decide +kernel)

def box12112_28_gram1075 : Tree 12 := .split 8 0x75635120768381635063653261326032 2 8 (-96415740332584) box12112_28_gram1076 box12112_28_gram1085
private theorem box12112_28_gram1075_checked : box12112_28_gram1075.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1053_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1075_run box12112_28_gram1075_left_eq box12112_28_gram1075_right_eq box12112_28_gram1076_checked box12112_28_gram1085_checked

def box12112_28_gram1053 : Tree 12 := .split 1 0x2130 3 6 (91526551771896) box12112_28_gram1054 box12112_28_gram1075
private theorem box12112_28_gram1053_checked : box12112_28_gram1053.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1049_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1053_run box12112_28_gram1053_left_eq box12112_28_gram1053_right_eq box12112_28_gram1054_checked box12112_28_gram1075_checked

def box12112_28_gram1049 : Tree 12 := .split 1 0x6582 2 3 (60485458353265) box12112_28_gram1050 box12112_28_gram1053
theorem box12112_28_gram1049_checked : box12112_28_gram1049.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1048_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1049_run box12112_28_gram1049_left_eq box12112_28_gram1049_right_eq box12112_28_gram1050_checked box12112_28_gram1053_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
