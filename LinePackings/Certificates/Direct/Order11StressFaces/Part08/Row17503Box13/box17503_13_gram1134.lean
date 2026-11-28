module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1036_right.bind (run row17503Orientation.signs 3 0x91a451a487a1))).map Grid.toRows)
private def box17503_13_gram1134_run0 : Option (Grid 11) := box17503_13_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1134_run0_eq : (box17503_13_gram1036_right.bind (run row17503Orientation.signs 3 0x91a451a487a1)) = box17503_13_gram1134_run0 := by decide +kernel

private theorem box17503_13_gram1134_run : box17503_13_gram1036_right.bind (run row17503Orientation.signs 3 0x91a451a487a1) = box17503_13_gram1134_run0 :=
  box17503_13_gram1134_run0_eq

private def box17503_13_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1134_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram1134_left : Option (Grid 11) := box17503_13_gram1134_leftRows.map Grid.ofRows
private theorem box17503_13_gram1134_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1134_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram1134_left := by decide +kernel

private def box17503_13_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1134_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram1134_right : Option (Grid 11) := box17503_13_gram1134_rightRows.map Grid.ofRows
private theorem box17503_13_gram1134_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1134_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram1134_right := by decide +kernel

private def box17503_13_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1134_left.bind (run row17503Orientation.signs 8 0x619464a961a995a895a39381a9419031a31075a853a891a8a38787a1a081))).map Grid.toRows)
private def box17503_13_gram1135_run0 : Option (Grid 11) := box17503_13_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1135_run0_eq : (box17503_13_gram1134_left.bind (run row17503Orientation.signs 8 0x619464a961a995a895a39381a9419031a31075a853a891a8a38787a1a081)) = box17503_13_gram1135_run0 := by decide +kernel

private def box17503_13_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1135_run0.bind (run row17503Orientation.signs 7 0x619464a961a995a895a39381a941))).map Grid.toRows)
private def box17503_13_gram1135_run8 : Option (Grid 11) := box17503_13_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1135_run8_eq : (box17503_13_gram1135_run0.bind (run row17503Orientation.signs 7 0x619464a961a995a895a39381a941)) = box17503_13_gram1135_run8 := by decide +kernel

private theorem box17503_13_gram1135_run : box17503_13_gram1134_left.bind (run row17503Orientation.signs 15 0x619464a961a995a895a39381a9419031a31075a853a891a8a38787a1a081) = box17503_13_gram1135_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x619464a961a995a895a39381a9419031a31075a853a891a8a38787a1a081 box17503_13_gram1135_run0_eq (box17503_13_gram1135_run8_eq)

private def box17503_13_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1135_run8 0 0 1 8 (169977468075024) false).map Grid.toRows)
private def box17503_13_gram1135_left : Option (Grid 11) := box17503_13_gram1135_leftRows.map Grid.ofRows
private theorem box17503_13_gram1135_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1135_run8 0 0 1 8 (169977468075024) false = box17503_13_gram1135_left := by decide +kernel

private def box17503_13_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1135_run8 0 0 1 8 (169977468075024) true).map Grid.toRows)
private def box17503_13_gram1135_right : Option (Grid 11) := box17503_13_gram1135_rightRows.map Grid.ofRows
private theorem box17503_13_gram1135_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1135_run8 0 0 1 8 (169977468075024) true = box17503_13_gram1135_right := by decide +kernel

private def box17503_13_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1135_left.bind (run row17503Orientation.signs 8 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198a0985098718384a18491a08190818031))).map Grid.toRows)
private def box17503_13_gram1136_run0 : Option (Grid 11) := box17503_13_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1136_run0_eq : (box17503_13_gram1135_left.bind (run row17503Orientation.signs 8 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198a0985098718384a18491a08190818031)) = box17503_13_gram1136_run0 := by decide +kernel

private def box17503_13_gram1136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1136_run0.bind (run row17503Orientation.signs 8 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198))).map Grid.toRows)
private def box17503_13_gram1136_run8 : Option (Grid 11) := box17503_13_gram1136_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1136_run8_eq : (box17503_13_gram1136_run0.bind (run row17503Orientation.signs 8 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198)) = box17503_13_gram1136_run8 := by decide +kernel

private def box17503_13_gram1136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1136_run8.bind (run row17503Orientation.signs 8 0x652065105062605260818671657161306310619460846052657164806380639461946084605286716571648061946052503140316480))).map Grid.toRows)
private def box17503_13_gram1136_run16 : Option (Grid 11) := box17503_13_gram1136_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1136_run16_eq : (box17503_13_gram1136_run8.bind (run row17503Orientation.signs 8 0x652065105062605260818671657161306310619460846052657164806380639461946084605286716571648061946052503140316480)) = box17503_13_gram1136_run16 := by decide +kernel

private def box17503_13_gram1136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1136_run16.bind (run row17503Orientation.signs 8 0x6520651050626052608186716571613063106194608460526571648063806394619460846052))).map Grid.toRows)
private def box17503_13_gram1136_run24 : Option (Grid 11) := box17503_13_gram1136_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1136_run24_eq : (box17503_13_gram1136_run16.bind (run row17503Orientation.signs 8 0x6520651050626052608186716571613063106194608460526571648063806394619460846052)) = box17503_13_gram1136_run24 := by decide +kernel

private def box17503_13_gram1136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1136_run24.bind (run row17503Orientation.signs 8 0x65206510506260526081867165716130631061946084))).map Grid.toRows)
private def box17503_13_gram1136_run32 : Option (Grid 11) := box17503_13_gram1136_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1136_run32_eq : (box17503_13_gram1136_run24.bind (run row17503Orientation.signs 8 0x65206510506260526081867165716130631061946084)) = box17503_13_gram1136_run32 := by decide +kernel

private def box17503_13_gram1136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1136_run32.bind (run row17503Orientation.signs 3 0x652065105062))).map Grid.toRows)
private def box17503_13_gram1136_run40 : Option (Grid 11) := box17503_13_gram1136_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1136_run40_eq : (box17503_13_gram1136_run32.bind (run row17503Orientation.signs 3 0x652065105062)) = box17503_13_gram1136_run40 := by decide +kernel

private theorem box17503_13_gram1136_run : box17503_13_gram1135_left.bind (run row17503Orientation.signs 43 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198a0985098718384a18491a08190818031) = box17503_13_gram1136_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198a0985098718384a18491a08190818031 box17503_13_gram1136_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198 box17503_13_gram1136_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x652065105062605260818671657161306310619460846052657164806380639461946084605286716571648061946052503140316480 box17503_13_gram1136_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x6520651050626052608186716571613063106194608460526571648063806394619460846052 box17503_13_gram1136_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x65206510506260526081867165716130631061946084 box17503_13_gram1136_run32_eq (box17503_13_gram1136_run40_eq)))))

def box17503_13_gram1136 : Tree 11 := .close 43 0x65206510506260526081867165716130631061946084605265716480638063946194608460528671657164806194605250314031648053a860524381408186716571a3105198a0985098718384a18491a08190818031
private theorem box17503_13_gram1136_checked : box17503_13_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1135_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1136_run (by decide +kernel)

private def box17503_13_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1135_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_13_gram1137_run0 : Option (Grid 11) := box17503_13_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1137_run0_eq : (box17503_13_gram1135_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_13_gram1137_run0 := by decide +kernel

private theorem box17503_13_gram1137_run : box17503_13_gram1135_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_13_gram1137_run0 :=
  box17503_13_gram1137_run0_eq

def box17503_13_gram1137 : Tree 11 := .close 1 0xa081
private theorem box17503_13_gram1137_checked : box17503_13_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1135_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1137_run (by decide +kernel)

def box17503_13_gram1135 : Tree 11 := .split 15 0x619464a961a995a895a39381a9419031a31075a853a891a8a38787a1a081 1 8 (169977468075024) box17503_13_gram1136 box17503_13_gram1137
private theorem box17503_13_gram1135_checked : box17503_13_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1134_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1135_run box17503_13_gram1135_left_eq box17503_13_gram1135_right_eq box17503_13_gram1136_checked box17503_13_gram1137_checked

private def box17503_13_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1134_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1138_run0 : Option (Grid 11) := box17503_13_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1138_run0_eq : (box17503_13_gram1134_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1138_run0 := by decide +kernel

private theorem box17503_13_gram1138_run : box17503_13_gram1134_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1138_run0 :=
  box17503_13_gram1138_run0_eq

private def box17503_13_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1138_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram1138_left : Option (Grid 11) := box17503_13_gram1138_leftRows.map Grid.ofRows
private theorem box17503_13_gram1138_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1138_run0 0 0 1 8 (176191523173517) false = box17503_13_gram1138_left := by decide +kernel

private def box17503_13_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1138_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram1138_right : Option (Grid 11) := box17503_13_gram1138_rightRows.map Grid.ofRows
private theorem box17503_13_gram1138_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1138_run0 0 0 1 8 (176191523173517) true = box17503_13_gram1138_right := by decide +kernel

private def box17503_13_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1138_left.bind (run row17503Orientation.signs 3 0x903193818031))).map Grid.toRows)
private def box17503_13_gram1139_run0 : Option (Grid 11) := box17503_13_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1139_run0_eq : (box17503_13_gram1138_left.bind (run row17503Orientation.signs 3 0x903193818031)) = box17503_13_gram1139_run0 := by decide +kernel

private theorem box17503_13_gram1139_run : box17503_13_gram1138_left.bind (run row17503Orientation.signs 3 0x903193818031) = box17503_13_gram1139_run0 :=
  box17503_13_gram1139_run0_eq

private def box17503_13_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1139_run0 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1139_left : Option (Grid 11) := box17503_13_gram1139_leftRows.map Grid.ofRows
private theorem box17503_13_gram1139_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1139_run0 0 0 1 10 (138346814106349) false = box17503_13_gram1139_left := by decide +kernel

private def box17503_13_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1139_run0 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1139_right : Option (Grid 11) := box17503_13_gram1139_rightRows.map Grid.ofRows
private theorem box17503_13_gram1139_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1139_run0 0 0 1 10 (138346814106349) true = box17503_13_gram1139_right := by decide +kernel

private def box17503_13_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1139_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_13_gram1140_run0 : Option (Grid 11) := box17503_13_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1140_run0_eq : (box17503_13_gram1139_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_13_gram1140_run0 := by decide +kernel

private theorem box17503_13_gram1140_run : box17503_13_gram1139_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_13_gram1140_run0 :=
  box17503_13_gram1140_run0_eq

private def box17503_13_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1140_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1140_left : Option (Grid 11) := box17503_13_gram1140_leftRows.map Grid.ofRows
private theorem box17503_13_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1140_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram1140_left := by decide +kernel

private def box17503_13_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1140_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1140_right : Option (Grid 11) := box17503_13_gram1140_rightRows.map Grid.ofRows
private theorem box17503_13_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1140_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram1140_right := by decide +kernel

private def box17503_13_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1140_left.bind (run row17503Orientation.signs 8 0x619464a995a895a1a94191a861a851a8718387a1))).map Grid.toRows)
private def box17503_13_gram1141_run0 : Option (Grid 11) := box17503_13_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1141_run0_eq : (box17503_13_gram1140_left.bind (run row17503Orientation.signs 8 0x619464a995a895a1a94191a861a851a8718387a1)) = box17503_13_gram1141_run0 := by decide +kernel

private def box17503_13_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1141_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_13_gram1141_run8 : Option (Grid 11) := box17503_13_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1141_run8_eq : (box17503_13_gram1141_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_13_gram1141_run8 := by decide +kernel

private theorem box17503_13_gram1141_run : box17503_13_gram1140_left.bind (run row17503Orientation.signs 10 0x619464a995a895a1a94191a861a851a8718387a1) = box17503_13_gram1141_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a995a895a1a94191a861a851a8718387a1 box17503_13_gram1141_run0_eq (box17503_13_gram1141_run8_eq)

private def box17503_13_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1141_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1141_left : Option (Grid 11) := box17503_13_gram1141_leftRows.map Grid.ofRows
private theorem box17503_13_gram1141_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1141_run8 0 0 1 8 (164169362333132) false = box17503_13_gram1141_left := by decide +kernel

private def box17503_13_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1141_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1141_right : Option (Grid 11) := box17503_13_gram1141_rightRows.map Grid.ofRows
private theorem box17503_13_gram1141_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1141_run8 0 0 1 8 (164169362333132) true = box17503_13_gram1141_right := by decide +kernel

private def box17503_13_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1141_left.bind (run row17503Orientation.signs 8 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198718384a1a38143819081708186718031))).map Grid.toRows)
private def box17503_13_gram1142_run0 : Option (Grid 11) := box17503_13_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1142_run0_eq : (box17503_13_gram1141_left.bind (run row17503Orientation.signs 8 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198718384a1a38143819081708186718031)) = box17503_13_gram1142_run0 := by decide +kernel

private def box17503_13_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1142_run0.bind (run row17503Orientation.signs 8 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198))).map Grid.toRows)
private def box17503_13_gram1142_run8 : Option (Grid 11) := box17503_13_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1142_run8_eq : (box17503_13_gram1142_run0.bind (run row17503Orientation.signs 8 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198)) = box17503_13_gram1142_run8 := by decide +kernel

private def box17503_13_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1142_run8.bind (run row17503Orientation.signs 8 0x861060846152605265718690648061309076619460526571648063806120))).map Grid.toRows)
private def box17503_13_gram1142_run16 : Option (Grid 11) := box17503_13_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1142_run16_eq : (box17503_13_gram1142_run8.bind (run row17503Orientation.signs 8 0x861060846152605265718690648061309076619460526571648063806120)) = box17503_13_gram1142_run16 := by decide +kernel

private def box17503_13_gram1142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1142_run16.bind (run row17503Orientation.signs 7 0x8610608461526052657186906480))).map Grid.toRows)
private def box17503_13_gram1142_run24 : Option (Grid 11) := box17503_13_gram1142_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1142_run24_eq : (box17503_13_gram1142_run16.bind (run row17503Orientation.signs 7 0x8610608461526052657186906480)) = box17503_13_gram1142_run24 := by decide +kernel

private theorem box17503_13_gram1142_run : box17503_13_gram1141_left.bind (run row17503Orientation.signs 31 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198718384a1a38143819081708186718031) = box17503_13_gram1142_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198718384a1a38143819081708186718031 box17503_13_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198 box17503_13_gram1142_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x861060846152605265718690648061309076619460526571648063806120 box17503_13_gram1142_run16_eq (box17503_13_gram1142_run24_eq)))

def box17503_13_gram1142 : Tree 11 := .close 31 0x86106084615260526571869064806130907661946052657164806380612060526571403197a175a1503153a85198718384a1a38143819081708186718031
private theorem box17503_13_gram1142_checked : box17503_13_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1141_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1142_run (by decide +kernel)

private def box17503_13_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1141_right.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a140a1a981a3814381a081908184318031))).map Grid.toRows)
private def box17503_13_gram1143_run0 : Option (Grid 11) := box17503_13_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1143_run0_eq : (box17503_13_gram1141_right.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a140a1a981a3814381a081908184318031)) = box17503_13_gram1143_run0 := by decide +kernel

private def box17503_13_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1143_run0.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a1))).map Grid.toRows)
private def box17503_13_gram1143_run8 : Option (Grid 11) := box17503_13_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1143_run8_eq : (box17503_13_gram1143_run0.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a1)) = box17503_13_gram1143_run8 := by decide +kernel

private def box17503_13_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1143_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a8))).map Grid.toRows)
private def box17503_13_gram1143_run16 : Option (Grid 11) := box17503_13_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1143_run16_eq : (box17503_13_gram1143_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a8)) = box17503_13_gram1143_run16 := by decide +kernel

private def box17503_13_gram1143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1143_run16.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671))).map Grid.toRows)
private def box17503_13_gram1143_run24 : Option (Grid 11) := box17503_13_gram1143_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1143_run24_eq : (box17503_13_gram1143_run16.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671)) = box17503_13_gram1143_run24 := by decide +kernel

private def box17503_13_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1143_run24.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a8))).map Grid.toRows)
private def box17503_13_gram1143_run32 : Option (Grid 11) := box17503_13_gram1143_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1143_run32_eq : (box17503_13_gram1143_run24.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a8)) = box17503_13_gram1143_run32 := by decide +kernel

private def box17503_13_gram1143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1143_run32.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062))).map Grid.toRows)
private def box17503_13_gram1143_run40 : Option (Grid 11) := box17503_13_gram1143_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1143_run40_eq : (box17503_13_gram1143_run32.bind (run row17503Orientation.signs 8 0x9062605260816571927172617251869021303210519850983295619460849062)) = box17503_13_gram1143_run40 := by decide +kernel

private def box17503_13_gram1143_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1143_run40.bind (run row17503Orientation.signs 8 0x90626052608165719271726172518690))).map Grid.toRows)
private def box17503_13_gram1143_run48 : Option (Grid 11) := box17503_13_gram1143_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1143_run48_eq : (box17503_13_gram1143_run40.bind (run row17503Orientation.signs 8 0x90626052608165719271726172518690)) = box17503_13_gram1143_run48 := by decide +kernel

private theorem box17503_13_gram1143_run : box17503_13_gram1141_right.bind (run row17503Orientation.signs 56 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a140a1a981a3814381a081908184318031) = box17503_13_gram1143_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a140a1a981a3814381a081908184318031 box17503_13_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a1 box17503_13_gram1143_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a8 box17503_13_gram1143_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671 box17503_13_gram1143_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a8 box17503_13_gram1143_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x9062605260816571927172617251869021303210519850983295619460849062 box17503_13_gram1143_run40_eq (box17503_13_gram1143_run48_eq))))))

def box17503_13_gram1143 : Tree 11 := .close 56 0x9062605260816571927172617251869021303210519850983295619460849062605275a18671657164a961a997a895a893a851986194608492a375a193818671a251a94150314031215064a995a853a891a861a851a850a8519887a184a150a140a1a981a3814381a081908184318031
private theorem box17503_13_gram1143_checked : box17503_13_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1141_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1143_run (by decide +kernel)

def box17503_13_gram1141 : Tree 11 := .split 10 0x619464a995a895a1a94191a861a851a8718387a1 1 8 (164169362333132) box17503_13_gram1142 box17503_13_gram1143
private theorem box17503_13_gram1141_checked : box17503_13_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1140_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1141_run box17503_13_gram1141_left_eq box17503_13_gram1141_right_eq box17503_13_gram1142_checked box17503_13_gram1143_checked

private def box17503_13_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1140_right.bind (run row17503Orientation.signs 5 0x54a1a94153a851a8a381))).map Grid.toRows)
private def box17503_13_gram1144_run0 : Option (Grid 11) := box17503_13_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1144_run0_eq : (box17503_13_gram1140_right.bind (run row17503Orientation.signs 5 0x54a1a94153a851a8a381)) = box17503_13_gram1144_run0 := by decide +kernel

private theorem box17503_13_gram1144_run : box17503_13_gram1140_right.bind (run row17503Orientation.signs 5 0x54a1a94153a851a8a381) = box17503_13_gram1144_run0 :=
  box17503_13_gram1144_run0_eq

private def box17503_13_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1144_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1144_left : Option (Grid 11) := box17503_13_gram1144_leftRows.map Grid.ofRows
private theorem box17503_13_gram1144_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1144_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1144_left := by decide +kernel

private def box17503_13_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1144_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1144_right : Option (Grid 11) := box17503_13_gram1144_rightRows.map Grid.ofRows
private theorem box17503_13_gram1144_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1144_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1144_right := by decide +kernel

private def box17503_13_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1144_left.bind (run row17503Orientation.signs 7 0x519895a89543438184a193818031))).map Grid.toRows)
private def box17503_13_gram1145_run0 : Option (Grid 11) := box17503_13_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1145_run0_eq : (box17503_13_gram1144_left.bind (run row17503Orientation.signs 7 0x519895a89543438184a193818031)) = box17503_13_gram1145_run0 := by decide +kernel

private theorem box17503_13_gram1145_run : box17503_13_gram1144_left.bind (run row17503Orientation.signs 7 0x519895a89543438184a193818031) = box17503_13_gram1145_run0 :=
  box17503_13_gram1145_run0_eq

private def box17503_13_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1145_run0 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1145_left : Option (Grid 11) := box17503_13_gram1145_leftRows.map Grid.ofRows
private theorem box17503_13_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1145_run0 0 0 8 10 (-107402298732383) false = box17503_13_gram1145_left := by decide +kernel

private def box17503_13_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1145_run0 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1145_right : Option (Grid 11) := box17503_13_gram1145_rightRows.map Grid.ofRows
private theorem box17503_13_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1145_run0 0 0 8 10 (-107402298732383) true = box17503_13_gram1145_right := by decide +kernel

private def box17503_13_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1145_left.bind (run row17503Orientation.signs 5 0x938191a851a8718387a1))).map Grid.toRows)
private def box17503_13_gram1146_run0 : Option (Grid 11) := box17503_13_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1146_run0_eq : (box17503_13_gram1145_left.bind (run row17503Orientation.signs 5 0x938191a851a8718387a1)) = box17503_13_gram1146_run0 := by decide +kernel

private theorem box17503_13_gram1146_run : box17503_13_gram1145_left.bind (run row17503Orientation.signs 5 0x938191a851a8718387a1) = box17503_13_gram1146_run0 :=
  box17503_13_gram1146_run0_eq

private def box17503_13_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1146_run0 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1146_left : Option (Grid 11) := box17503_13_gram1146_leftRows.map Grid.ofRows
private theorem box17503_13_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1146_run0 0 0 1 10 (132157911031555) false = box17503_13_gram1146_left := by decide +kernel

private def box17503_13_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1146_run0 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1146_right : Option (Grid 11) := box17503_13_gram1146_rightRows.map Grid.ofRows
private theorem box17503_13_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1146_run0 0 0 1 10 (132157911031555) true = box17503_13_gram1146_right := by decide +kernel

private def box17503_13_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1146_left.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a850a897a175a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_13_gram1147_run0 : Option (Grid 11) := box17503_13_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1147_run0_eq : (box17503_13_gram1146_left.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a850a897a175a1a381a081a251a941a031)) = box17503_13_gram1147_run0 := by decide +kernel

private def box17503_13_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1147_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a8))).map Grid.toRows)
private def box17503_13_gram1147_run8 : Option (Grid 11) := box17503_13_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1147_run8_eq : (box17503_13_gram1147_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a8)) = box17503_13_gram1147_run8 := by decide +kernel

private def box17503_13_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1147_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a251325121306120321032a921a97296927661946052))).map Grid.toRows)
private def box17503_13_gram1147_run16 : Option (Grid 11) := box17503_13_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1147_run16_eq : (box17503_13_gram1147_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a251325121306120321032a921a97296927661946052)) = box17503_13_gram1147_run16 := by decide +kernel

private def box17503_13_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1147_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a25132512130))).map Grid.toRows)
private def box17503_13_gram1147_run24 : Option (Grid 11) := box17503_13_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1147_run24_eq : (box17503_13_gram1147_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a291a2717261a25132512130)) = box17503_13_gram1147_run24 := by decide +kernel

private def box17503_13_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1147_run24.bind (run row17503Orientation.signs 1 0x9352))).map Grid.toRows)
private def box17503_13_gram1147_run32 : Option (Grid 11) := box17503_13_gram1147_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1147_run32_eq : (box17503_13_gram1147_run24.bind (run row17503Orientation.signs 1 0x9352)) = box17503_13_gram1147_run32 := by decide +kernel

private theorem box17503_13_gram1147_run : box17503_13_gram1146_left.bind (run row17503Orientation.signs 33 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a850a897a175a1a381a081a251a941a031) = box17503_13_gram1147_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a850a897a175a1a381a081a251a941a031 box17503_13_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a8 box17503_13_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9352953292a1a291a2717261a251325121306120321032a921a97296927661946052 box17503_13_gram1147_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9352953292a1a291a2717261a25132512130 box17503_13_gram1147_run24_eq (box17503_13_gram1147_run32_eq))))

def box17503_13_gram1147 : Tree 11 := .close 33 0x9352953292a1a291a2717261a251325121306120321032a921a9729692766194605292a1a251725121a064a995a853a851a850a897a175a1a381a081a251a941a031
private theorem box17503_13_gram1147_checked : box17503_13_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1146_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1147_run (by decide +kernel)

private def box17503_13_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1146_right.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8519891a4718387a184a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1148_run0 : Option (Grid 11) := box17503_13_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1148_run0_eq : (box17503_13_gram1146_right.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8519891a4718387a184a1a381a081a941)) = box17503_13_gram1148_run0 := by decide +kernel

private def box17503_13_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1148_run0.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8))).map Grid.toRows)
private def box17503_13_gram1148_run8 : Option (Grid 11) := box17503_13_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1148_run8_eq : (box17503_13_gram1148_run0.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8)) = box17503_13_gram1148_run8 := by decide +kernel

private def box17503_13_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1148_run8.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a96194504397a175a154a170a143819081))).map Grid.toRows)
private def box17503_13_gram1148_run16 : Option (Grid 11) := box17503_13_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1148_run16_eq : (box17503_13_gram1148_run8.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a96194504397a175a154a170a143819081)) = box17503_13_gram1148_run16 := by decide +kernel

private def box17503_13_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1148_run16.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a9))).map Grid.toRows)
private def box17503_13_gram1148_run24 : Option (Grid 11) := box17503_13_gram1148_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1148_run24_eq : (box17503_13_gram1148_run16.bind (run row17503Orientation.signs 8 0x506260816571869061205098907661946052657164a9)) = box17503_13_gram1148_run24 := by decide +kernel

private def box17503_13_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1148_run24.bind (run row17503Orientation.signs 3 0x506260816571))).map Grid.toRows)
private def box17503_13_gram1148_run32 : Option (Grid 11) := box17503_13_gram1148_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1148_run32_eq : (box17503_13_gram1148_run24.bind (run row17503Orientation.signs 3 0x506260816571)) = box17503_13_gram1148_run32 := by decide +kernel

private theorem box17503_13_gram1148_run : box17503_13_gram1146_right.bind (run row17503Orientation.signs 35 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8519891a4718387a184a1a381a081a941) = box17503_13_gram1148_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8519891a4718387a184a1a381a081a941 box17503_13_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8 box17503_13_gram1148_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x506260816571869061205098907661946052657164a96194504397a175a154a170a143819081 box17503_13_gram1148_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x506260816571869061205098907661946052657164a9 box17503_13_gram1148_run24_eq (box17503_13_gram1148_run32_eq))))

def box17503_13_gram1148 : Tree 11 := .close 35 0x506260816571869061205098907661946052657164a96194504397a175a154a170a1438190814081a94164a995a853a891a861a851a8519891a4718387a184a1a381a081a941
private theorem box17503_13_gram1148_checked : box17503_13_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1146_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1148_run (by decide +kernel)

def box17503_13_gram1146 : Tree 11 := .split 5 0x938191a851a8718387a1 1 10 (132157911031555) box17503_13_gram1147 box17503_13_gram1148
private theorem box17503_13_gram1146_checked : box17503_13_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1145_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1146_run box17503_13_gram1146_left_eq box17503_13_gram1146_right_eq box17503_13_gram1147_checked box17503_13_gram1148_checked

private def box17503_13_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1145_right.bind (run row17503Orientation.signs 8 0xa25121a07183a25121a087a575a17183605250a8a081a25191a851a8a083a381))).map Grid.toRows)
private def box17503_13_gram1149_run0 : Option (Grid 11) := box17503_13_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1149_run0_eq : (box17503_13_gram1145_right.bind (run row17503Orientation.signs 8 0xa25121a07183a25121a087a575a17183605250a8a081a25191a851a8a083a381)) = box17503_13_gram1149_run0 := by decide +kernel

private def box17503_13_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1149_run0.bind (run row17503Orientation.signs 8 0xa25121a07183a25121a087a575a17183))).map Grid.toRows)
private def box17503_13_gram1149_run8 : Option (Grid 11) := box17503_13_gram1149_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1149_run8_eq : (box17503_13_gram1149_run0.bind (run row17503Orientation.signs 8 0xa25121a07183a25121a087a575a17183)) = box17503_13_gram1149_run8 := by decide +kernel

private theorem box17503_13_gram1149_run : box17503_13_gram1145_right.bind (run row17503Orientation.signs 16 0xa25121a07183a25121a087a575a17183605250a8a081a25191a851a8a083a381) = box17503_13_gram1149_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a07183a25121a087a575a17183605250a8a081a25191a851a8a083a381 box17503_13_gram1149_run0_eq (box17503_13_gram1149_run8_eq)

private def box17503_13_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1149_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1149_left : Option (Grid 11) := box17503_13_gram1149_leftRows.map Grid.ofRows
private theorem box17503_13_gram1149_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1149_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1149_left := by decide +kernel

private def box17503_13_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1149_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1149_right : Option (Grid 11) := box17503_13_gram1149_rightRows.map Grid.ofRows
private theorem box17503_13_gram1149_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1149_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1149_right := by decide +kernel

private def box17503_13_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1149_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a397a175a184a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_13_gram1150_run0 : Option (Grid 11) := box17503_13_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1150_run0_eq : (box17503_13_gram1149_left.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a397a175a184a1a381a081a251a94121a0)) = box17503_13_gram1150_run0 := by decide +kernel

private def box17503_13_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1150_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a3))).map Grid.toRows)
private def box17503_13_gram1150_run8 : Option (Grid 11) := box17503_13_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1150_run8_eq : (box17503_13_gram1150_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a3)) = box17503_13_gram1150_run8 := by decide +kernel

private def box17503_13_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1150_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a1))).map Grid.toRows)
private def box17503_13_gram1150_run16 : Option (Grid 11) := box17503_13_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1150_run16_eq : (box17503_13_gram1150_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a1)) = box17503_13_gram1150_run16 := by decide +kernel

private def box17503_13_gram1150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1150_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210))).map Grid.toRows)
private def box17503_13_gram1150_run24 : Option (Grid 11) := box17503_13_gram1150_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1150_run24_eq : (box17503_13_gram1150_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637297a192a142a1a25172514251325121303210)) = box17503_13_gram1150_run24 := by decide +kernel

private def box17503_13_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1150_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637297a1))).map Grid.toRows)
private def box17503_13_gram1150_run32 : Option (Grid 11) := box17503_13_gram1150_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1150_run32_eq : (box17503_13_gram1150_run24.bind (run row17503Orientation.signs 6 0x4296927664536592637297a1)) = box17503_13_gram1150_run32 := by decide +kernel

private theorem box17503_13_gram1150_run : box17503_13_gram1149_left.bind (run row17503Orientation.signs 38 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a397a175a184a1a381a081a251a94121a0) = box17503_13_gram1150_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a397a175a184a1a381a081a251a94121a0 box17503_13_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a3 box17503_13_gram1150_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a1 box17503_13_gram1150_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4296927664536592637297a192a142a1a25172514251325121303210 box17503_13_gram1150_run24_eq (box17503_13_gram1150_run32_eq))))

def box17503_13_gram1150 : Tree 11 := .close 38 0x4296927664536592637297a192a142a1a25172514251325121303210729692767183a94387a175a154a192a14381a2517251325121a053a851a887a397a175a184a1a381a081a251a94121a0
private theorem box17503_13_gram1150_checked : box17503_13_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1149_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1150_run (by decide +kernel)

private def box17503_13_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1149_right.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a791a4718387a175a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1151_run0 : Option (Grid 11) := box17503_13_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1151_run0_eq : (box17503_13_gram1149_right.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a791a4718387a175a184a140a1a381a081)) = box17503_13_gram1151_run0 := by decide +kernel

private def box17503_13_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1151_run0.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a7))).map Grid.toRows)
private def box17503_13_gram1151_run8 : Option (Grid 11) := box17503_13_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1151_run8_eq : (box17503_13_gram1151_run0.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a7)) = box17503_13_gram1151_run8 := by decide +kernel

private def box17503_13_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1151_run8.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251))).map Grid.toRows)
private def box17503_13_gram1151_run16 : Option (Grid 11) := box17503_13_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1151_run16_eq : (box17503_13_gram1151_run8.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251)) = box17503_13_gram1151_run16 := by decide +kernel

private def box17503_13_gram1151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1151_run16.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194))).map Grid.toRows)
private def box17503_13_gram1151_run24 : Option (Grid 11) := box17503_13_gram1151_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1151_run24_eq : (box17503_13_gram1151_run16.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194)) = box17503_13_gram1151_run24 := by decide +kernel

private def box17503_13_gram1151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1151_run24.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a251))).map Grid.toRows)
private def box17503_13_gram1151_run32 : Option (Grid 11) := box17503_13_gram1151_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1151_run32_eq : (box17503_13_gram1151_run24.bind (run row17503Orientation.signs 8 0x90737092907297627062605292a16571a2717261a251)) = box17503_13_gram1151_run32 := by decide +kernel

private def box17503_13_gram1151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1151_run32.bind (run row17503Orientation.signs 3 0x907370929072))).map Grid.toRows)
private def box17503_13_gram1151_run40 : Option (Grid 11) := box17503_13_gram1151_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1151_run40_eq : (box17503_13_gram1151_run32.bind (run row17503Orientation.signs 3 0x907370929072)) = box17503_13_gram1151_run40 := by decide +kernel

private theorem box17503_13_gram1151_run : box17503_13_gram1149_right.bind (run row17503Orientation.signs 43 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a791a4718387a175a184a140a1a381a081) = box17503_13_gram1151_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a791a4718387a175a184a140a1a381a081 box17503_13_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a7 box17503_13_gram1151_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251 box17503_13_gram1151_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194 box17503_13_gram1151_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90737092907297627062605292a16571a2717261a251 box17503_13_gram1151_run32_eq (box17503_13_gram1151_run40_eq)))))

def box17503_13_gram1151 : Tree 11 := .close 43 0x90737092907297627062605292a16571a2717261a25172517521213061203210729692766194605297a175a192a170a1908172513251a94121a0648053a891a851a850a886a791a4718387a175a184a140a1a381a081
private theorem box17503_13_gram1151_checked : box17503_13_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1149_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1151_run (by decide +kernel)

def box17503_13_gram1149 : Tree 11 := .split 16 0xa25121a07183a25121a087a575a17183605250a8a081a25191a851a8a083a381 1 10 (132157911031555) box17503_13_gram1150 box17503_13_gram1151
private theorem box17503_13_gram1149_checked : box17503_13_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1145_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1149_run box17503_13_gram1149_left_eq box17503_13_gram1149_right_eq box17503_13_gram1150_checked box17503_13_gram1151_checked

def box17503_13_gram1145 : Tree 11 := .split 7 0x519895a89543438184a193818031 8 10 (-107402298732383) box17503_13_gram1146 box17503_13_gram1149
private theorem box17503_13_gram1145_checked : box17503_13_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1144_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1145_run box17503_13_gram1145_left_eq box17503_13_gram1145_right_eq box17503_13_gram1146_checked box17503_13_gram1149_checked

private def box17503_13_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1144_right.bind (run row17503Orientation.signs 8 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a184a140a1a981a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram1152_run0 : Option (Grid 11) := box17503_13_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1152_run0_eq : (box17503_13_gram1144_right.bind (run row17503Orientation.signs 8 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a184a140a1a981a3814381a08184318031)) = box17503_13_gram1152_run0 := by decide +kernel

private def box17503_13_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1152_run0.bind (run row17503Orientation.signs 8 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a1))).map Grid.toRows)
private def box17503_13_gram1152_run8 : Option (Grid 11) := box17503_13_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1152_run8_eq : (box17503_13_gram1152_run0.bind (run row17503Orientation.signs 8 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a1)) = box17503_13_gram1152_run8 := by decide +kernel

private def box17503_13_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1152_run8.bind (run row17503Orientation.signs 8 0x40314351619475a154a1503164a95198))).map Grid.toRows)
private def box17503_13_gram1152_run16 : Option (Grid 11) := box17503_13_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1152_run16_eq : (box17503_13_gram1152_run8.bind (run row17503Orientation.signs 8 0x40314351619475a154a1503164a95198)) = box17503_13_gram1152_run16 := by decide +kernel

private theorem box17503_13_gram1152_run : box17503_13_gram1144_right.bind (run row17503Orientation.signs 24 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a184a140a1a981a3814381a08184318031) = box17503_13_gram1152_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a184a140a1a981a3814381a08184318031 box17503_13_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a1 box17503_13_gram1152_run8_eq (box17503_13_gram1152_run16_eq))

private def box17503_13_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1152_run16 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram1152_left : Option (Grid 11) := box17503_13_gram1152_leftRows.map Grid.ofRows
private theorem box17503_13_gram1152_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1152_run16 0 0 8 10 (-107402298732383) false = box17503_13_gram1152_left := by decide +kernel

private def box17503_13_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1152_run16 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram1152_right : Option (Grid 11) := box17503_13_gram1152_rightRows.map Grid.ofRows
private theorem box17503_13_gram1152_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1152_run16 0 0 8 10 (-107402298732383) true = box17503_13_gram1152_right := by decide +kernel

private def box17503_13_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1152_left.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a891a861a851a890a887a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1153_run0 : Option (Grid 11) := box17503_13_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1153_run0_eq : (box17503_13_gram1152_left.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a891a861a851a890a887a140a1a381a081)) = box17503_13_gram1153_run0 := by decide +kernel

private def box17503_13_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1153_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a8))).map Grid.toRows)
private def box17503_13_gram1153_run8 : Option (Grid 11) := box17503_13_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1153_run8_eq : (box17503_13_gram1153_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a8)) = box17503_13_gram1153_run8 := by decide +kernel

private def box17503_13_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1153_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064806194504360528671657143514031648061206194))).map Grid.toRows)
private def box17503_13_gram1153_run16 : Option (Grid 11) := box17503_13_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1153_run16_eq : (box17503_13_gram1153_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265714031869064806194504360528671657143514031648061206194)) = box17503_13_gram1153_run16 := by decide +kernel

private def box17503_13_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1153_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648061945043))).map Grid.toRows)
private def box17503_13_gram1153_run24 : Option (Grid 11) := box17503_13_gram1153_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1153_run24_eq : (box17503_13_gram1153_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657140318690648061945043)) = box17503_13_gram1153_run24 := by decide +kernel

private def box17503_13_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1153_run24.bind (run row17503Orientation.signs 4 0x8630861063106194))).map Grid.toRows)
private def box17503_13_gram1153_run32 : Option (Grid 11) := box17503_13_gram1153_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1153_run32_eq : (box17503_13_gram1153_run24.bind (run row17503Orientation.signs 4 0x8630861063106194)) = box17503_13_gram1153_run32 := by decide +kernel

private theorem box17503_13_gram1153_run : box17503_13_gram1152_left.bind (run row17503Orientation.signs 36 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a891a861a851a890a887a140a1a381a081) = box17503_13_gram1153_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a891a861a851a890a887a140a1a381a081 box17503_13_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a8 box17503_13_gram1153_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x86308610631061946084605265714031869064806194504360528671657143514031648061206194 box17503_13_gram1153_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x863086106310619460846052657140318690648061945043 box17503_13_gram1153_run24_eq (box17503_13_gram1153_run32_eq))))

def box17503_13_gram1153 : Tree 11 := .close 36 0x863086106310619460846052657140318690648061945043605286716571435140316480612061945043605254a1867165714351503153a891a861a851a890a887a140a1a381a081
private theorem box17503_13_gram1153_checked : box17503_13_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1152_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1153_run (by decide +kernel)

private def box17503_13_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1152_right.bind (run row17503Orientation.signs 8 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031215053a891a861a851a890a850a8a381))).map Grid.toRows)
private def box17503_13_gram1154_run0 : Option (Grid 11) := box17503_13_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1154_run0_eq : (box17503_13_gram1152_right.bind (run row17503Orientation.signs 8 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031215053a891a861a851a890a850a8a381)) = box17503_13_gram1154_run0 := by decide +kernel

private def box17503_13_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1154_run0.bind (run row17503Orientation.signs 8 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031))).map Grid.toRows)
private def box17503_13_gram1154_run8 : Option (Grid 11) := box17503_13_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1154_run8_eq : (box17503_13_gram1154_run0.bind (run row17503Orientation.signs 8 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031)) = box17503_13_gram1154_run8 := by decide +kernel

private def box17503_13_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1154_run8.bind (run row17503Orientation.signs 8 0x61806130861061946084605265718690648063808630612063106194608460528671657164806120619450436052867165714031648021506120619450436052867165714351403164802150))).map Grid.toRows)
private def box17503_13_gram1154_run16 : Option (Grid 11) := box17503_13_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1154_run16_eq : (box17503_13_gram1154_run8.bind (run row17503Orientation.signs 8 0x61806130861061946084605265718690648063808630612063106194608460528671657164806120619450436052867165714031648021506120619450436052867165714351403164802150)) = box17503_13_gram1154_run16 := by decide +kernel

private def box17503_13_gram1154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1154_run16.bind (run row17503Orientation.signs 8 0x618061308610619460846052657186906480638086306120631061946084605286716571648061206194504360528671657140316480215061206194))).map Grid.toRows)
private def box17503_13_gram1154_run24 : Option (Grid 11) := box17503_13_gram1154_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1154_run24_eq : (box17503_13_gram1154_run16.bind (run row17503Orientation.signs 8 0x618061308610619460846052657186906480638086306120631061946084605286716571648061206194504360528671657140316480215061206194)) = box17503_13_gram1154_run24 := by decide +kernel

private def box17503_13_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1154_run24.bind (run row17503Orientation.signs 8 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043))).map Grid.toRows)
private def box17503_13_gram1154_run32 : Option (Grid 11) := box17503_13_gram1154_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1154_run32_eq : (box17503_13_gram1154_run24.bind (run row17503Orientation.signs 8 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043)) = box17503_13_gram1154_run32 := by decide +kernel

private def box17503_13_gram1154_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1154_run32.bind (run row17503Orientation.signs 8 0x61806130861061946084605265718690648063808630612063106194))).map Grid.toRows)
private def box17503_13_gram1154_run40 : Option (Grid 11) := box17503_13_gram1154_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1154_run40_eq : (box17503_13_gram1154_run32.bind (run row17503Orientation.signs 8 0x61806130861061946084605265718690648063808630612063106194)) = box17503_13_gram1154_run40 := by decide +kernel

private def box17503_13_gram1154_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1154_run40.bind (run row17503Orientation.signs 6 0x618061308610619460846052))).map Grid.toRows)
private def box17503_13_gram1154_run48 : Option (Grid 11) := box17503_13_gram1154_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1154_run48_eq : (box17503_13_gram1154_run40.bind (run row17503Orientation.signs 6 0x618061308610619460846052)) = box17503_13_gram1154_run48 := by decide +kernel

private theorem box17503_13_gram1154_run : box17503_13_gram1152_right.bind (run row17503Orientation.signs 54 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031215053a891a861a851a890a850a8a381) = box17503_13_gram1154_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031215053a891a861a851a890a850a8a381 box17503_13_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031 box17503_13_gram1154_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x61806130861061946084605265718690648063808630612063106194608460528671657164806120619450436052867165714031648021506120619450436052867165714351403164802150 box17503_13_gram1154_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x618061308610619460846052657186906480638086306120631061946084605286716571648061206194504360528671657140316480215061206194 box17503_13_gram1154_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043 box17503_13_gram1154_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x61806130861061946084605265718690648063808630612063106194 box17503_13_gram1154_run40_eq (box17503_13_gram1154_run48_eq))))))

def box17503_13_gram1154 : Tree 11 := .close 54 0x6180613086106194608460526571869064806380863061206310619460846052867165716480612061945043605286716571403164802150612061945043605286716571435140316480215061206194605254a18671657143515031215053a891a861a851a890a850a8a381
private theorem box17503_13_gram1154_checked : box17503_13_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1152_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1154_run (by decide +kernel)

def box17503_13_gram1152 : Tree 11 := .split 24 0x40314351619475a154a1503164a951989081a94195a853a891a87183954387a184a140a1a981a3814381a08184318031 8 10 (-107402298732383) box17503_13_gram1153 box17503_13_gram1154
private theorem box17503_13_gram1152_checked : box17503_13_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1144_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1152_run box17503_13_gram1152_left_eq box17503_13_gram1152_right_eq box17503_13_gram1153_checked box17503_13_gram1154_checked

def box17503_13_gram1144 : Tree 11 := .split 5 0x54a1a94153a851a8a381 1 8 (164169362333132) box17503_13_gram1145 box17503_13_gram1152
private theorem box17503_13_gram1144_checked : box17503_13_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1140_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1144_run box17503_13_gram1144_left_eq box17503_13_gram1144_right_eq box17503_13_gram1145_checked box17503_13_gram1152_checked

def box17503_13_gram1140 : Tree 11 := .split 1 0x84a1 8 10 (-113591201807177) box17503_13_gram1141 box17503_13_gram1144
private theorem box17503_13_gram1140_checked : box17503_13_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1139_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1140_run box17503_13_gram1140_left_eq box17503_13_gram1140_right_eq box17503_13_gram1141_checked box17503_13_gram1144_checked

private def box17503_13_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1139_right.bind (run row17503Orientation.signs 8 0x619464a995a150a1a94191a8519891a451a4718387a1a081a031))).map Grid.toRows)
private def box17503_13_gram1155_run0 : Option (Grid 11) := box17503_13_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1155_run0_eq : (box17503_13_gram1139_right.bind (run row17503Orientation.signs 8 0x619464a995a150a1a94191a8519891a451a4718387a1a081a031)) = box17503_13_gram1155_run0 := by decide +kernel

private def box17503_13_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1155_run0.bind (run row17503Orientation.signs 5 0x619464a995a150a1a941))).map Grid.toRows)
private def box17503_13_gram1155_run8 : Option (Grid 11) := box17503_13_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1155_run8_eq : (box17503_13_gram1155_run0.bind (run row17503Orientation.signs 5 0x619464a995a150a1a941)) = box17503_13_gram1155_run8 := by decide +kernel

private theorem box17503_13_gram1155_run : box17503_13_gram1139_right.bind (run row17503Orientation.signs 13 0x619464a995a150a1a94191a8519891a451a4718387a1a081a031) = box17503_13_gram1155_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x619464a995a150a1a94191a8519891a451a4718387a1a081a031 box17503_13_gram1155_run0_eq (box17503_13_gram1155_run8_eq)

private def box17503_13_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1155_run8 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1155_left : Option (Grid 11) := box17503_13_gram1155_leftRows.map Grid.ofRows
private theorem box17503_13_gram1155_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1155_run8 0 0 8 10 (-113591201807177) false = box17503_13_gram1155_left := by decide +kernel

private def box17503_13_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1155_run8 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1155_right : Option (Grid 11) := box17503_13_gram1155_rightRows.map Grid.ofRows
private theorem box17503_13_gram1155_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1155_run8 0 0 8 10 (-113591201807177) true = box17503_13_gram1155_right := by decide +kernel

private def box17503_13_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1155_left.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a861a851a887a184a140a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram1156_run0 : Option (Grid 11) := box17503_13_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1156_run0_eq : (box17503_13_gram1155_left.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a861a851a887a184a140a1a981a381a081)) = box17503_13_gram1156_run0 := by decide +kernel

private def box17503_13_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1156_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a8))).map Grid.toRows)
private def box17503_13_gram1156_run8 : Option (Grid 11) := box17503_13_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1156_run8_eq : (box17503_13_gram1156_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a8)) = box17503_13_gram1156_run8 := by decide +kernel

private def box17503_13_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1156_run8.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571))).map Grid.toRows)
private def box17503_13_gram1156_run16 : Option (Grid 11) := box17503_13_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1156_run16_eq : (box17503_13_gram1156_run8.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571)) = box17503_13_gram1156_run16 := by decide +kernel

private def box17503_13_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1156_run16.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a8))).map Grid.toRows)
private def box17503_13_gram1156_run24 : Option (Grid 11) := box17503_13_gram1156_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1156_run24_eq : (box17503_13_gram1156_run16.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a8)) = box17503_13_gram1156_run24 := by decide +kernel

private def box17503_13_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1156_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480519850986194906260526571))).map Grid.toRows)
private def box17503_13_gram1156_run32 : Option (Grid 11) := box17503_13_gram1156_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1156_run32_eq : (box17503_13_gram1156_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480519850986194906260526571)) = box17503_13_gram1156_run32 := by decide +kernel

private def box17503_13_gram1156_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1156_run32.bind (run row17503Orientation.signs 7 0x8630861063106194608460526571))).map Grid.toRows)
private def box17503_13_gram1156_run40 : Option (Grid 11) := box17503_13_gram1156_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1156_run40_eq : (box17503_13_gram1156_run32.bind (run row17503Orientation.signs 7 0x8630861063106194608460526571)) = box17503_13_gram1156_run40 := by decide +kernel

private theorem box17503_13_gram1156_run : box17503_13_gram1155_left.bind (run row17503Orientation.signs 47 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a861a851a887a184a140a1a981a381a081) = box17503_13_gram1156_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a861a851a887a184a140a1a981a381a081 box17503_13_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a8 box17503_13_gram1156_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571 box17503_13_gram1156_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a8 box17503_13_gram1156_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x863086106310619460846052657186906480519850986194906260526571 box17503_13_gram1156_run32_eq (box17503_13_gram1156_run40_eq)))))

def box17503_13_gram1156 : Tree 11 := .close 47 0x8630861063106194608460526571869064805198509861949062605265719271903150316480215061a997a895a851986194608460528491938186716571a941503164a995a875a893a853a891a861a851a887a184a140a1a981a381a081
private theorem box17503_13_gram1156_checked : box17503_13_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1155_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1156_run (by decide +kernel)

private def box17503_13_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1155_right.bind (run row17503Orientation.signs 3 0x95a891a861a8))).map Grid.toRows)
private def box17503_13_gram1157_run0 : Option (Grid 11) := box17503_13_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1157_run0_eq : (box17503_13_gram1155_right.bind (run row17503Orientation.signs 3 0x95a891a861a8)) = box17503_13_gram1157_run0 := by decide +kernel

private theorem box17503_13_gram1157_run : box17503_13_gram1155_right.bind (run row17503Orientation.signs 3 0x95a891a861a8) = box17503_13_gram1157_run0 :=
  box17503_13_gram1157_run0_eq

private def box17503_13_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1157_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1157_left : Option (Grid 11) := box17503_13_gram1157_leftRows.map Grid.ofRows
private theorem box17503_13_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1157_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1157_left := by decide +kernel

private def box17503_13_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1157_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1157_right : Option (Grid 11) := box17503_13_gram1157_rightRows.map Grid.ofRows
private theorem box17503_13_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1157_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1157_right := by decide +kernel

private def box17503_13_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1157_left.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198718384a140a184919381a08190818031))).map Grid.toRows)
private def box17503_13_gram1158_run0 : Option (Grid 11) := box17503_13_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1158_run0_eq : (box17503_13_gram1157_left.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198718384a140a184919381a08190818031)) = box17503_13_gram1158_run0 := by decide +kernel

private def box17503_13_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1158_run0.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198))).map Grid.toRows)
private def box17503_13_gram1158_run8 : Option (Grid 11) := box17503_13_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1158_run8_eq : (box17503_13_gram1158_run0.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198)) = box17503_13_gram1158_run8 := by decide +kernel

private def box17503_13_gram1158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1158_run8.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a1))).map Grid.toRows)
private def box17503_13_gram1158_run16 : Option (Grid 11) := box17503_13_gram1158_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1158_run16_eq : (box17503_13_gram1158_run8.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a1)) = box17503_13_gram1158_run16 := by decide +kernel

private def box17503_13_gram1158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1158_run16.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480))).map Grid.toRows)
private def box17503_13_gram1158_run24 : Option (Grid 11) := box17503_13_gram1158_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1158_run24_eq : (box17503_13_gram1158_run16.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480)) = box17503_13_gram1158_run24 := by decide +kernel

private def box17503_13_gram1158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1158_run24.bind (run row17503Orientation.signs 8 0x605260816571869061306520509863946194608490626052657186906480638061206084924390626052867165714296))).map Grid.toRows)
private def box17503_13_gram1158_run32 : Option (Grid 11) := box17503_13_gram1158_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1158_run32_eq : (box17503_13_gram1158_run24.bind (run row17503Orientation.signs 8 0x605260816571869061306520509863946194608490626052657186906480638061206084924390626052867165714296)) = box17503_13_gram1158_run32 := by decide +kernel

private def box17503_13_gram1158_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1158_run32.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098639461946084906260526571869064806380))).map Grid.toRows)
private def box17503_13_gram1158_run40 : Option (Grid 11) := box17503_13_gram1158_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1158_run40_eq : (box17503_13_gram1158_run32.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098639461946084906260526571869064806380)) = box17503_13_gram1158_run40 := by decide +kernel

private def box17503_13_gram1158_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1158_run40.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394))).map Grid.toRows)
private def box17503_13_gram1158_run48 : Option (Grid 11) := box17503_13_gram1158_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1158_run48_eq : (box17503_13_gram1158_run40.bind (run row17503Orientation.signs 8 0x60526081657186906130652050986394)) = box17503_13_gram1158_run48 := by decide +kernel

private theorem box17503_13_gram1158_run : box17503_13_gram1157_left.bind (run row17503Orientation.signs 56 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198718384a140a184919381a08190818031) = box17503_13_gram1158_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198718384a140a184919381a08190818031 box17503_13_gram1158_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198 box17503_13_gram1158_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a1 box17503_13_gram1158_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480 box17503_13_gram1158_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x605260816571869061306520509863946194608490626052657186906480638061206084924390626052867165714296 box17503_13_gram1158_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x6052608165718690613065205098639461946084906260526571869064806380 box17503_13_gram1158_run40_eq (box17503_13_gram1158_run48_eq))))))

def box17503_13_gram1158 : Tree 11 := .close 56 0x60526081657186906130652050986394619460849062605265718690648063806120608492439062605286716571429661946084648060528671657161946480605286716571619442516480605275a154a192a143818671a251215050a85198718384a140a184919381a08190818031
private theorem box17503_13_gram1158_checked : box17503_13_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1157_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1158_run (by decide +kernel)

private def box17503_13_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1157_right.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a170a140a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram1159_run0 : Option (Grid 11) := box17503_13_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1159_run0_eq : (box17503_13_gram1157_right.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a170a140a1a981a3819381a08190818031)) = box17503_13_gram1159_run0 := by decide +kernel

private def box17503_13_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1159_run0.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a1))).map Grid.toRows)
private def box17503_13_gram1159_run8 : Option (Grid 11) := box17503_13_gram1159_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1159_run8_eq : (box17503_13_gram1159_run0.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a1)) = box17503_13_gram1159_run8 := by decide +kernel

private def box17503_13_gram1159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1159_run8.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a8))).map Grid.toRows)
private def box17503_13_gram1159_run16 : Option (Grid 11) := box17503_13_gram1159_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1159_run16_eq : (box17503_13_gram1159_run8.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a8)) = box17503_13_gram1159_run16 := by decide +kernel

private def box17503_13_gram1159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1159_run16.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a851983295))).map Grid.toRows)
private def box17503_13_gram1159_run24 : Option (Grid 11) := box17503_13_gram1159_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1159_run24_eq : (box17503_13_gram1159_run16.bind (run row17503Orientation.signs 8 0x90626052657192716071726150315021213061a997a851983295)) = box17503_13_gram1159_run24 := by decide +kernel

private def box17503_13_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1159_run24.bind (run row17503Orientation.signs 5 0x90626052657192716071))).map Grid.toRows)
private def box17503_13_gram1159_run32 : Option (Grid 11) := box17503_13_gram1159_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1159_run32_eq : (box17503_13_gram1159_run24.bind (run row17503Orientation.signs 5 0x90626052657192716071)) = box17503_13_gram1159_run32 := by decide +kernel

private theorem box17503_13_gram1159_run : box17503_13_gram1157_right.bind (run row17503Orientation.signs 37 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a170a140a1a981a3819381a08190818031) = box17503_13_gram1159_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a170a140a1a981a3819381a08190818031 box17503_13_gram1159_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a1 box17503_13_gram1159_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a8 box17503_13_gram1159_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90626052657192716071726150315021213061a997a851983295 box17503_13_gram1159_run24_eq (box17503_13_gram1159_run32_eq))))

def box17503_13_gram1159 : Tree 11 := .close 37 0x90626052657192716071726150315021213061a997a8519832956194608492a3a251a94164a995a875a853a891a851a8519886a7708387a184a170a140a1a981a3819381a08190818031
private theorem box17503_13_gram1159_checked : box17503_13_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1157_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1159_run (by decide +kernel)

def box17503_13_gram1157 : Tree 11 := .split 3 0x95a891a861a8 1 8 (164169362333132) box17503_13_gram1158 box17503_13_gram1159
private theorem box17503_13_gram1157_checked : box17503_13_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1155_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1157_run box17503_13_gram1157_left_eq box17503_13_gram1157_right_eq box17503_13_gram1158_checked box17503_13_gram1159_checked

def box17503_13_gram1155 : Tree 11 := .split 13 0x619464a995a150a1a94191a8519891a451a4718387a1a081a031 8 10 (-113591201807177) box17503_13_gram1156 box17503_13_gram1157
private theorem box17503_13_gram1155_checked : box17503_13_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1139_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1155_run box17503_13_gram1155_left_eq box17503_13_gram1155_right_eq box17503_13_gram1156_checked box17503_13_gram1157_checked

def box17503_13_gram1139 : Tree 11 := .split 3 0x903193818031 1 10 (138346814106349) box17503_13_gram1140 box17503_13_gram1155
private theorem box17503_13_gram1139_checked : box17503_13_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1138_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1139_run box17503_13_gram1139_left_eq box17503_13_gram1139_right_eq box17503_13_gram1140_checked box17503_13_gram1155_checked

private def box17503_13_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1138_right.bind (run row17503Orientation.signs 8 0x5198903195a39381a941a31053a891a887a1a381a08184318031))).map Grid.toRows)
private def box17503_13_gram1160_run0 : Option (Grid 11) := box17503_13_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1160_run0_eq : (box17503_13_gram1138_right.bind (run row17503Orientation.signs 8 0x5198903195a39381a941a31053a891a887a1a381a08184318031)) = box17503_13_gram1160_run0 := by decide +kernel

private def box17503_13_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1160_run0.bind (run row17503Orientation.signs 5 0x5198903195a39381a941))).map Grid.toRows)
private def box17503_13_gram1160_run8 : Option (Grid 11) := box17503_13_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1160_run8_eq : (box17503_13_gram1160_run0.bind (run row17503Orientation.signs 5 0x5198903195a39381a941)) = box17503_13_gram1160_run8 := by decide +kernel

private theorem box17503_13_gram1160_run : box17503_13_gram1138_right.bind (run row17503Orientation.signs 13 0x5198903195a39381a941a31053a891a887a1a381a08184318031) = box17503_13_gram1160_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198903195a39381a941a31053a891a887a1a381a08184318031 box17503_13_gram1160_run0_eq (box17503_13_gram1160_run8_eq)

private def box17503_13_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1160_run8 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1160_left : Option (Grid 11) := box17503_13_gram1160_leftRows.map Grid.ofRows
private theorem box17503_13_gram1160_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1160_run8 0 0 1 10 (138346814106349) false = box17503_13_gram1160_left := by decide +kernel

private def box17503_13_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1160_run8 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1160_right : Option (Grid 11) := box17503_13_gram1160_rightRows.map Grid.ofRows
private theorem box17503_13_gram1160_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1160_run8 0 0 1 10 (138346814106349) true = box17503_13_gram1160_right := by decide +kernel

private def box17503_13_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1160_left.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a853a8708384a154a170a140a1a941a210))).map Grid.toRows)
private def box17503_13_gram1161_run0 : Option (Grid 11) := box17503_13_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1161_run0_eq : (box17503_13_gram1160_left.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a853a8708384a154a170a140a1a941a210)) = box17503_13_gram1161_run0 := by decide +kernel

private def box17503_13_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1161_run0.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a8))).map Grid.toRows)
private def box17503_13_gram1161_run8 : Option (Grid 11) := box17503_13_gram1161_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1161_run8_eq : (box17503_13_gram1161_run0.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a8)) = box17503_13_gram1161_run8 := by decide +kernel

private def box17503_13_gram1161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1161_run8.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a8))).map Grid.toRows)
private def box17503_13_gram1161_run16 : Option (Grid 11) := box17503_13_gram1161_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1161_run16_eq : (box17503_13_gram1161_run8.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a8)) = box17503_13_gram1161_run16 := by decide +kernel

private def box17503_13_gram1161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1161_run16.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692434296924342969243321042964251215060845043))).map Grid.toRows)
private def box17503_13_gram1161_run24 : Option (Grid 11) := box17503_13_gram1161_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1161_run24_eq : (box17503_13_gram1161_run16.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692434296924342969243321042964251215060845043)) = box17503_13_gram1161_run24 := by decide +kernel

private def box17503_13_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1161_run24.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243))).map Grid.toRows)
private def box17503_13_gram1161_run32 : Option (Grid 11) := box17503_13_gram1161_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1161_run32_eq : (box17503_13_gram1161_run24.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924342969243)) = box17503_13_gram1161_run32 := by decide +kernel

private def box17503_13_gram1161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1161_run32.bind (run row17503Orientation.signs 2 0x42969243))).map Grid.toRows)
private def box17503_13_gram1161_run40 : Option (Grid 11) := box17503_13_gram1161_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1161_run40_eq : (box17503_13_gram1161_run32.bind (run row17503Orientation.signs 2 0x42969243)) = box17503_13_gram1161_run40 := by decide +kernel

private theorem box17503_13_gram1161_run : box17503_13_gram1160_left.bind (run row17503Orientation.signs 42 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a853a8708384a154a170a140a1a941a210) = box17503_13_gram1161_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a853a8708384a154a170a140a1a941a210 box17503_13_gram1161_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a8 box17503_13_gram1161_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a8 box17503_13_gram1161_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x429692434296924342969243429692434296924342969243321042964251215060845043 box17503_13_gram1161_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x4296924342969243429692434296924342969243 box17503_13_gram1161_run32_eq (box17503_13_gram1161_run40_eq)))))

private def box17503_13_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1161_run40 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram1161_left : Option (Grid 11) := box17503_13_gram1161_leftRows.map Grid.ofRows
private theorem box17503_13_gram1161_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1161_run40 0 0 8 10 (-113591201807177) false = box17503_13_gram1161_left := by decide +kernel

private def box17503_13_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1161_run40 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram1161_right : Option (Grid 11) := box17503_13_gram1161_rightRows.map Grid.ofRows
private theorem box17503_13_gram1161_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1161_run40 0 0 8 10 (-113591201807177) true = box17503_13_gram1161_right := by decide +kernel

private def box17503_13_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1161_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1162_run0 : Option (Grid 11) := box17503_13_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1162_run0_eq : (box17503_13_gram1161_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1162_run0 := by decide +kernel

private theorem box17503_13_gram1162_run : box17503_13_gram1161_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1162_run0 :=
  box17503_13_gram1162_run0_eq

def box17503_13_gram1162 : Tree 11 := .close 1 0x91a8
private theorem box17503_13_gram1162_checked : box17503_13_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1161_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1162_run (by decide +kernel)

private def box17503_13_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1161_right.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480215065985198429692435043605265714351503197a895a875a853a842969243))).map Grid.toRows)
private def box17503_13_gram1163_run0 : Option (Grid 11) := box17503_13_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1163_run0_eq : (box17503_13_gram1161_right.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480215065985198429692435043605265714351503197a895a875a853a842969243)) = box17503_13_gram1163_run0 := by decide +kernel

private def box17503_13_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1163_run0.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a1435142514031648021506598519842969243504360526571))).map Grid.toRows)
private def box17503_13_gram1163_run8 : Option (Grid 11) := box17503_13_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1163_run8_eq : (box17503_13_gram1163_run0.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a1435142514031648021506598519842969243504360526571)) = box17503_13_gram1163_run8 := by decide +kernel

private def box17503_13_gram1163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1163_run8.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480))).map Grid.toRows)
private def box17503_13_gram1163_run16 : Option (Grid 11) := box17503_13_gram1163_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1163_run16_eq : (box17503_13_gram1163_run8.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480)) = box17503_13_gram1163_run16 := by decide +kernel

private def box17503_13_gram1163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1163_run16.bind (run row17503Orientation.signs 8 0x4096908580946094409390625062605292716071726170614031617021306598509861946084325490625062605260714351869064804296619460849243))).map Grid.toRows)
private def box17503_13_gram1163_run24 : Option (Grid 11) := box17503_13_gram1163_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1163_run24_eq : (box17503_13_gram1163_run16.bind (run row17503Orientation.signs 8 0x4096908580946094409390625062605292716071726170614031617021306598509861946084325490625062605260714351869064804296619460849243)) = box17503_13_gram1163_run24 := by decide +kernel

private def box17503_13_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1163_run24.bind (run row17503Orientation.signs 8 0x40969085809460944093906250626052927160717261706140316170213065985098619460843254906250626052))).map Grid.toRows)
private def box17503_13_gram1163_run32 : Option (Grid 11) := box17503_13_gram1163_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1163_run32_eq : (box17503_13_gram1163_run24.bind (run row17503Orientation.signs 8 0x40969085809460944093906250626052927160717261706140316170213065985098619460843254906250626052)) = box17503_13_gram1163_run32 := by decide +kernel

private def box17503_13_gram1163_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1163_run32.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130))).map Grid.toRows)
private def box17503_13_gram1163_run40 : Option (Grid 11) := box17503_13_gram1163_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1163_run40_eq : (box17503_13_gram1163_run32.bind (run row17503Orientation.signs 8 0x409690858094609440939062506260529271607172617061403161702130)) = box17503_13_gram1163_run40 := by decide +kernel

private def box17503_13_gram1163_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1163_run40.bind (run row17503Orientation.signs 7 0x4096908580946094409390625062))).map Grid.toRows)
private def box17503_13_gram1163_run48 : Option (Grid 11) := box17503_13_gram1163_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1163_run48_eq : (box17503_13_gram1163_run40.bind (run row17503Orientation.signs 7 0x4096908580946094409390625062)) = box17503_13_gram1163_run48 := by decide +kernel

private theorem box17503_13_gram1163_run : box17503_13_gram1161_right.bind (run row17503Orientation.signs 55 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480215065985198429692435043605265714351503197a895a875a853a842969243) = box17503_13_gram1163_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480215065985198429692435043605265714351503197a895a875a853a842969243 box17503_13_gram1163_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a1435142514031648021506598519842969243504360526571 box17503_13_gram1163_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480 box17503_13_gram1163_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x4096908580946094409390625062605292716071726170614031617021306598509861946084325490625062605260714351869064804296619460849243 box17503_13_gram1163_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x40969085809460944093906250626052927160717261706140316170213065985098619460843254906250626052 box17503_13_gram1163_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x409690858094609440939062506260529271607172617061403161702130 box17503_13_gram1163_run40_eq (box17503_13_gram1163_run48_eq))))))

def box17503_13_gram1163 : Tree 11 := .close 55 0x409690858094609440939062506260529271607172617061403161702130659850986194608432549062506260526071435186906480429661946084924350439062605254a14351425140316480215065985198429692435043605265714351503197a895a875a853a842969243
private theorem box17503_13_gram1163_checked : box17503_13_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1161_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1163_run (by decide +kernel)

def box17503_13_gram1161 : Tree 11 := .split 42 0x4296924342969243429692434296924342969243429692433210429642512150608450434031435154a192a18671a251215053a85198619450434351a31064a961a995a853a8708384a154a170a140a1a941a210 8 10 (-113591201807177) box17503_13_gram1162 box17503_13_gram1163
private theorem box17503_13_gram1161_checked : box17503_13_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1160_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1161_run box17503_13_gram1161_left_eq box17503_13_gram1161_right_eq box17503_13_gram1162_checked box17503_13_gram1163_checked

private def box17503_13_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1160_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1164_run0 : Option (Grid 11) := box17503_13_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1164_run0_eq : (box17503_13_gram1160_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1164_run0 := by decide +kernel

private theorem box17503_13_gram1164_run : box17503_13_gram1160_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1164_run0 :=
  box17503_13_gram1164_run0_eq

def box17503_13_gram1164 : Tree 11 := .close 1 0x91a8
private theorem box17503_13_gram1164_checked : box17503_13_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1160_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1164_run (by decide +kernel)

def box17503_13_gram1160 : Tree 11 := .split 13 0x5198903195a39381a941a31053a891a887a1a381a08184318031 1 10 (138346814106349) box17503_13_gram1161 box17503_13_gram1164
private theorem box17503_13_gram1160_checked : box17503_13_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1138_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1160_run box17503_13_gram1160_left_eq box17503_13_gram1160_right_eq box17503_13_gram1161_checked box17503_13_gram1164_checked

def box17503_13_gram1138 : Tree 11 := .split 1 0x91a8 1 8 (176191523173517) box17503_13_gram1139 box17503_13_gram1160
private theorem box17503_13_gram1138_checked : box17503_13_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1134_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1138_run box17503_13_gram1138_left_eq box17503_13_gram1138_right_eq box17503_13_gram1139_checked box17503_13_gram1160_checked

def box17503_13_gram1134 : Tree 11 := .split 3 0x91a451a487a1 8 10 (-125969007956764) box17503_13_gram1135 box17503_13_gram1138
theorem box17503_13_gram1134_checked : box17503_13_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1036_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1134_run box17503_13_gram1134_left_eq box17503_13_gram1134_right_eq box17503_13_gram1135_checked box17503_13_gram1138_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
