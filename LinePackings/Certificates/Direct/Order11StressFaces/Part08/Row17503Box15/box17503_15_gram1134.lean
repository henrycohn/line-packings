module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1133_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_15_gram1134_run0 : Option (Grid 11) := box17503_15_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1134_run0_eq : (box17503_15_gram1133_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_15_gram1134_run0 := by decide +kernel

private theorem box17503_15_gram1134_run : box17503_15_gram1133_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_15_gram1134_run0 :=
  box17503_15_gram1134_run0_eq

private def box17503_15_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1134_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1134_left : Option (Grid 11) := box17503_15_gram1134_leftRows.map Grid.ofRows
private theorem box17503_15_gram1134_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1134_run0 0 0 1 8 (129488755795221) false = box17503_15_gram1134_left := by decide +kernel

private def box17503_15_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1134_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1134_right : Option (Grid 11) := box17503_15_gram1134_rightRows.map Grid.ofRows
private theorem box17503_15_gram1134_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1134_run0 0 0 1 8 (129488755795221) true = box17503_15_gram1134_right := by decide +kernel

private def box17503_15_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1134_left.bind (run row17503Orientation.signs 6 0x40819081903184a193818031))).map Grid.toRows)
private def box17503_15_gram1135_run0 : Option (Grid 11) := box17503_15_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1135_run0_eq : (box17503_15_gram1134_left.bind (run row17503Orientation.signs 6 0x40819081903184a193818031)) = box17503_15_gram1135_run0 := by decide +kernel

private theorem box17503_15_gram1135_run : box17503_15_gram1134_left.bind (run row17503Orientation.signs 6 0x40819081903184a193818031) = box17503_15_gram1135_run0 :=
  box17503_15_gram1135_run0_eq

private def box17503_15_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1135_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1135_left : Option (Grid 11) := box17503_15_gram1135_leftRows.map Grid.ofRows
private theorem box17503_15_gram1135_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1135_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1135_left := by decide +kernel

private def box17503_15_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1135_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1135_right : Option (Grid 11) := box17503_15_gram1135_rightRows.map Grid.ofRows
private theorem box17503_15_gram1135_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1135_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1135_right := by decide +kernel

private def box17503_15_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1135_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram1136_run0 : Option (Grid 11) := box17503_15_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1136_run0_eq : (box17503_15_gram1135_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram1136_run0 := by decide +kernel

private theorem box17503_15_gram1136_run : box17503_15_gram1135_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram1136_run0 :=
  box17503_15_gram1136_run0_eq

private def box17503_15_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1136_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1136_left : Option (Grid 11) := box17503_15_gram1136_leftRows.map Grid.ofRows
private theorem box17503_15_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1136_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram1136_left := by decide +kernel

private def box17503_15_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1136_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1136_right : Option (Grid 11) := box17503_15_gram1136_rightRows.map Grid.ofRows
private theorem box17503_15_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1136_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram1136_right := by decide +kernel

private def box17503_15_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1136_left.bind (run row17503Orientation.signs 8 0x619464a9a98053a891a882a5a285718387a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram1137_run0 : Option (Grid 11) := box17503_15_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1137_run0_eq : (box17503_15_gram1136_left.bind (run row17503Orientation.signs 8 0x619464a9a98053a891a882a5a285718387a184a1a381a081)) = box17503_15_gram1137_run0 := by decide +kernel

private def box17503_15_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1137_run0.bind (run row17503Orientation.signs 4 0x619464a9a98053a8))).map Grid.toRows)
private def box17503_15_gram1137_run8 : Option (Grid 11) := box17503_15_gram1137_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1137_run8_eq : (box17503_15_gram1137_run0.bind (run row17503Orientation.signs 4 0x619464a9a98053a8)) = box17503_15_gram1137_run8 := by decide +kernel

private theorem box17503_15_gram1137_run : box17503_15_gram1136_left.bind (run row17503Orientation.signs 12 0x619464a9a98053a891a882a5a285718387a184a1a381a081) = box17503_15_gram1137_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x619464a9a98053a891a882a5a285718387a184a1a381a081 box17503_15_gram1137_run0_eq (box17503_15_gram1137_run8_eq)

private def box17503_15_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1137_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1137_left : Option (Grid 11) := box17503_15_gram1137_leftRows.map Grid.ofRows
private theorem box17503_15_gram1137_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1137_run8 0 0 1 8 (117554285930045) false = box17503_15_gram1137_left := by decide +kernel

private def box17503_15_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1137_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1137_right : Option (Grid 11) := box17503_15_gram1137_rightRows.map Grid.ofRows
private theorem box17503_15_gram1137_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1137_run8 0 0 1 8 (117554285930045) true = box17503_15_gram1137_right := by decide +kernel

private def box17503_15_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1137_left.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a174a17481a3819381a081908186718031))).map Grid.toRows)
private def box17503_15_gram1138_run0 : Option (Grid 11) := box17503_15_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1138_run0_eq : (box17503_15_gram1137_left.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a174a17481a3819381a081908186718031)) = box17503_15_gram1138_run0 := by decide +kernel

private def box17503_15_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1138_run0.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a1))).map Grid.toRows)
private def box17503_15_gram1138_run8 : Option (Grid 11) := box17503_15_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1138_run8_eq : (box17503_15_gram1138_run0.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a1)) = box17503_15_gram1138_run8 := by decide +kernel

private def box17503_15_gram1138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1138_run8.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a0))).map Grid.toRows)
private def box17503_15_gram1138_run16 : Option (Grid 11) := box17503_15_gram1138_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1138_run16_eq : (box17503_15_gram1138_run8.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a0)) = box17503_15_gram1138_run16 := by decide +kernel

private def box17503_15_gram1138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1138_run16.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a1))).map Grid.toRows)
private def box17503_15_gram1138_run24 : Option (Grid 11) := box17503_15_gram1138_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1138_run24_eq : (box17503_15_gram1138_run16.bind (run row17503Orientation.signs 8 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a1)) = box17503_15_gram1138_run24 := by decide +kernel

private def box17503_15_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1138_run24.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021808240))).map Grid.toRows)
private def box17503_15_gram1138_run32 : Option (Grid 11) := box17503_15_gram1138_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1138_run32_eq : (box17503_15_gram1138_run24.bind (run row17503Orientation.signs 8 0x74a2746272a142a172616490648021808240)) = box17503_15_gram1138_run32 := by decide +kernel

private def box17503_15_gram1138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1138_run32.bind (run row17503Orientation.signs 1 0x74a2))).map Grid.toRows)
private def box17503_15_gram1138_run40 : Option (Grid 11) := box17503_15_gram1138_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1138_run40_eq : (box17503_15_gram1138_run32.bind (run row17503Orientation.signs 1 0x74a2)) = box17503_15_gram1138_run40 := by decide +kernel

private theorem box17503_15_gram1138_run : box17503_15_gram1137_left.bind (run row17503Orientation.signs 41 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a174a17481a3819381a081908186718031) = box17503_15_gram1138_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a174a17481a3819381a081908186718031 box17503_15_gram1138_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a1 box17503_15_gram1138_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a0 box17503_15_gram1138_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a1 box17503_15_gram1138_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x74a2746272a142a172616490648021808240 box17503_15_gram1138_run32_eq (box17503_15_gram1138_run40_eq)))))

def box17503_15_gram1138 : Tree 11 := .close 41 0x74a2746272a142a17261649064802180824061204296a285619490a28692905292a142a182a064802180a2856052408182a042a0a980215051a850a8519895a384a174a17481a3819381a081908186718031
private theorem box17503_15_gram1138_checked : box17503_15_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1137_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1138_run (by decide +kernel)

private def box17503_15_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1137_right.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098718387a184a1a981a381a08190818031))).map Grid.toRows)
private def box17503_15_gram1139_run0 : Option (Grid 11) := box17503_15_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1139_run0_eq : (box17503_15_gram1137_right.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098718387a184a1a981a381a08190818031)) = box17503_15_gram1139_run0 := by decide +kernel

private def box17503_15_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1139_run0.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098))).map Grid.toRows)
private def box17503_15_gram1139_run8 : Option (Grid 11) := box17503_15_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1139_run8_eq : (box17503_15_gram1139_run0.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098)) = box17503_15_gram1139_run8 := by decide +kernel

private def box17503_15_gram1139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1139_run8.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941))).map Grid.toRows)
private def box17503_15_gram1139_run16 : Option (Grid 11) := box17503_15_gram1139_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1139_run16_eq : (box17503_15_gram1139_run8.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941)) = box17503_15_gram1139_run16 := by decide +kernel

private def box17503_15_gram1139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1139_run16.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9))).map Grid.toRows)
private def box17503_15_gram1139_run24 : Option (Grid 11) := box17503_15_gram1139_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1139_run24_eq : (box17503_15_gram1139_run16.bind (run row17503Orientation.signs 8 0x619464808671619460846480867161948490648061a9)) = box17503_15_gram1139_run24 := by decide +kernel

private def box17503_15_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1139_run24.bind (run row17503Orientation.signs 3 0x619464808671))).map Grid.toRows)
private def box17503_15_gram1139_run32 : Option (Grid 11) := box17503_15_gram1139_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1139_run32_eq : (box17503_15_gram1139_run24.bind (run row17503Orientation.signs 3 0x619464808671)) = box17503_15_gram1139_run32 := by decide +kernel

private theorem box17503_15_gram1139_run : box17503_15_gram1137_right.bind (run row17503Orientation.signs 35 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098718387a184a1a981a381a08190818031) = box17503_15_gram1139_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098718387a184a1a981a381a08190818031 box17503_15_gram1139_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098 box17503_15_gram1139_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941 box17503_15_gram1139_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x619464808671619460846480867161948490648061a9 box17503_15_gram1139_run24_eq (box17503_15_gram1139_run32_eq))))

private def box17503_15_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1139_run32 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1139_left : Option (Grid 11) := box17503_15_gram1139_leftRows.map Grid.ofRows
private theorem box17503_15_gram1139_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1139_run32 0 0 1 10 (133563052548788) false = box17503_15_gram1139_left := by decide +kernel

private def box17503_15_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1139_run32 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1139_right : Option (Grid 11) := box17503_15_gram1139_rightRows.map Grid.ofRows
private theorem box17503_15_gram1139_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1139_run32 0 0 1 10 (133563052548788) true = box17503_15_gram1139_right := by decide +kernel

private def box17503_15_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1139_left.bind (run row17503Orientation.signs 8 0x609440939062605292a16571a25121a0652051a850a86084718387a175a184a140a1a0818671))).map Grid.toRows)
private def box17503_15_gram1140_run0 : Option (Grid 11) := box17503_15_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1140_run0_eq : (box17503_15_gram1139_left.bind (run row17503Orientation.signs 8 0x609440939062605292a16571a25121a0652051a850a86084718387a175a184a140a1a0818671)) = box17503_15_gram1140_run0 := by decide +kernel

private def box17503_15_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1140_run0.bind (run row17503Orientation.signs 8 0x609440939062605292a16571a25121a0652051a850a8))).map Grid.toRows)
private def box17503_15_gram1140_run8 : Option (Grid 11) := box17503_15_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1140_run8_eq : (box17503_15_gram1140_run0.bind (run row17503Orientation.signs 8 0x609440939062605292a16571a25121a0652051a850a8)) = box17503_15_gram1140_run8 := by decide +kernel

private def box17503_15_gram1140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1140_run8.bind (run row17503Orientation.signs 3 0x609440939062))).map Grid.toRows)
private def box17503_15_gram1140_run16 : Option (Grid 11) := box17503_15_gram1140_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1140_run16_eq : (box17503_15_gram1140_run8.bind (run row17503Orientation.signs 3 0x609440939062)) = box17503_15_gram1140_run16 := by decide +kernel

private theorem box17503_15_gram1140_run : box17503_15_gram1139_left.bind (run row17503Orientation.signs 19 0x609440939062605292a16571a25121a0652051a850a86084718387a175a184a140a1a0818671) = box17503_15_gram1140_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x609440939062605292a16571a25121a0652051a850a86084718387a175a184a140a1a0818671 box17503_15_gram1140_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x609440939062605292a16571a25121a0652051a850a8 box17503_15_gram1140_run8_eq (box17503_15_gram1140_run16_eq))

def box17503_15_gram1140 : Tree 11 := .close 19 0x609440939062605292a16571a25121a0652051a850a86084718387a175a184a140a1a0818671
private theorem box17503_15_gram1140_checked : box17503_15_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1139_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1140_run (by decide +kernel)

private def box17503_15_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1139_right.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1657161a991a851a891a46084508454a3718387a175a184a1a3816371a941))).map Grid.toRows)
private def box17503_15_gram1141_run0 : Option (Grid 11) := box17503_15_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1141_run0_eq : (box17503_15_gram1139_right.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1657161a991a851a891a46084508454a3718387a175a184a1a3816371a941)) = box17503_15_gram1141_run0 := by decide +kernel

private def box17503_15_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1141_run0.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1657161a991a851a891a460845084))).map Grid.toRows)
private def box17503_15_gram1141_run8 : Option (Grid 11) := box17503_15_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1141_run8_eq : (box17503_15_gram1141_run0.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1657161a991a851a891a460845084)) = box17503_15_gram1141_run8 := by decide +kernel

private def box17503_15_gram1141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1141_run8.bind (run row17503Orientation.signs 8 0x86308620861063106194609490626052))).map Grid.toRows)
private def box17503_15_gram1141_run16 : Option (Grid 11) := box17503_15_gram1141_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1141_run16_eq : (box17503_15_gram1141_run8.bind (run row17503Orientation.signs 8 0x86308620861063106194609490626052)) = box17503_15_gram1141_run16 := by decide +kernel

private theorem box17503_15_gram1141_run : box17503_15_gram1139_right.bind (run row17503Orientation.signs 24 0x8630862086106310619460949062605292a1657161a991a851a891a46084508454a3718387a175a184a1a3816371a941) = box17503_15_gram1141_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8630862086106310619460949062605292a1657161a991a851a891a46084508454a3718387a175a184a1a3816371a941 box17503_15_gram1141_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8630862086106310619460949062605292a1657161a991a851a891a460845084 box17503_15_gram1141_run8_eq (box17503_15_gram1141_run16_eq))

def box17503_15_gram1141 : Tree 11 := .close 24 0x8630862086106310619460949062605292a1657161a991a851a891a46084508454a3718387a175a184a1a3816371a941
private theorem box17503_15_gram1141_checked : box17503_15_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1139_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1141_run (by decide +kernel)

def box17503_15_gram1139 : Tree 11 := .split 35 0x619464808671619460846480867161948490648061a9519895a360529381438140818671a941849061a975a893a853a891a850a8a098718387a184a1a981a381a08190818031 1 10 (133563052548788) box17503_15_gram1140 box17503_15_gram1141
private theorem box17503_15_gram1139_checked : box17503_15_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1137_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1139_run box17503_15_gram1139_left_eq box17503_15_gram1139_right_eq box17503_15_gram1140_checked box17503_15_gram1141_checked

def box17503_15_gram1137 : Tree 11 := .split 12 0x619464a9a98053a891a882a5a285718387a184a1a381a081 1 8 (117554285930045) box17503_15_gram1138 box17503_15_gram1139
private theorem box17503_15_gram1137_checked : box17503_15_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1136_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1137_run box17503_15_gram1137_left_eq box17503_15_gram1137_right_eq box17503_15_gram1138_checked box17503_15_gram1139_checked

private theorem box17503_15_gram1142_run : box17503_15_gram1136_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1136_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1136_right

private def box17503_15_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1136_right 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1142_left : Option (Grid 11) := box17503_15_gram1142_leftRows.map Grid.ofRows
private theorem box17503_15_gram1142_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1136_right 0 0 1 8 (117554285930045) false = box17503_15_gram1142_left := by decide +kernel

private def box17503_15_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1136_right 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1142_right : Option (Grid 11) := box17503_15_gram1142_rightRows.map Grid.ofRows
private theorem box17503_15_gram1142_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1136_right 0 0 1 8 (117554285930045) true = box17503_15_gram1142_right := by decide +kernel

private def box17503_15_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1142_left.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031))).map Grid.toRows)
private def box17503_15_gram1143_run0 : Option (Grid 11) := box17503_15_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1143_run0_eq : (box17503_15_gram1142_left.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031)) = box17503_15_gram1143_run0 := by decide +kernel

private def box17503_15_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1143_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0))).map Grid.toRows)
private def box17503_15_gram1143_run8 : Option (Grid 11) := box17503_15_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1143_run8_eq : (box17503_15_gram1143_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0)) = box17503_15_gram1143_run8 := by decide +kernel

private def box17503_15_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1143_run8.bind (run row17503Orientation.signs 3 0xa9419180a920))).map Grid.toRows)
private def box17503_15_gram1143_run16 : Option (Grid 11) := box17503_15_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1143_run16_eq : (box17503_15_gram1143_run8.bind (run row17503Orientation.signs 3 0xa9419180a920)) = box17503_15_gram1143_run16 := by decide +kernel

private theorem box17503_15_gram1143_run : box17503_15_gram1142_left.bind (run row17503Orientation.signs 19 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031) = box17503_15_gram1143_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031 box17503_15_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa9419180a920a28590a2905292a182a02180a28582a0 box17503_15_gram1143_run8_eq (box17503_15_gram1143_run16_eq))

def box17503_15_gram1143 : Tree 11 := .close 19 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031
private theorem box17503_15_gram1143_checked : box17503_15_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1142_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1143_run (by decide +kernel)

private def box17503_15_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1142_right.bind (run row17503Orientation.signs 8 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a850a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_15_gram1144_run0 : Option (Grid 11) := box17503_15_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1144_run0_eq : (box17503_15_gram1142_right.bind (run row17503Orientation.signs 8 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a850a8718387a184a1a381a08190818031)) = box17503_15_gram1144_run0 := by decide +kernel

private def box17503_15_gram1144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1144_run0.bind (run row17503Orientation.signs 8 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a8))).map Grid.toRows)
private def box17503_15_gram1144_run8 : Option (Grid 11) := box17503_15_gram1144_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1144_run8_eq : (box17503_15_gram1144_run0.bind (run row17503Orientation.signs 8 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a8)) = box17503_15_gram1144_run8 := by decide +kernel

private def box17503_15_gram1144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1144_run8.bind (run row17503Orientation.signs 8 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a0))).map Grid.toRows)
private def box17503_15_gram1144_run16 : Option (Grid 11) := box17503_15_gram1144_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1144_run16_eq : (box17503_15_gram1144_run8.bind (run row17503Orientation.signs 8 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a0)) = box17503_15_gram1144_run16 := by decide +kernel

private def box17503_15_gram1144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1144_run16.bind (run row17503Orientation.signs 8 0x312032a9217661949381a941648091806120))).map Grid.toRows)
private def box17503_15_gram1144_run24 : Option (Grid 11) := box17503_15_gram1144_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1144_run24_eq : (box17503_15_gram1144_run16.bind (run row17503Orientation.signs 8 0x312032a9217661949381a941648091806120)) = box17503_15_gram1144_run24 := by decide +kernel

private def box17503_15_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1144_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_15_gram1144_run32 : Option (Grid 11) := box17503_15_gram1144_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1144_run32_eq : (box17503_15_gram1144_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_15_gram1144_run32 := by decide +kernel

private theorem box17503_15_gram1144_run : box17503_15_gram1142_right.bind (run row17503Orientation.signs 33 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a850a8718387a184a1a381a08190818031) = box17503_15_gram1144_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a850a8718387a184a1a381a08190818031 box17503_15_gram1144_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a8 box17503_15_gram1144_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a0 box17503_15_gram1144_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a9217661949381a941648091806120 box17503_15_gram1144_run24_eq (box17503_15_gram1144_run32_eq))))

def box17503_15_gram1144 : Tree 11 := .close 33 0x312032a9217661949381a94164809180612090a28692905292a172a12180a28582a021a0a2856052408182a0a980958091a850a8718387a184a1a381a08190818031
private theorem box17503_15_gram1144_checked : box17503_15_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1142_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1144_run (by decide +kernel)

def box17503_15_gram1142 : Tree 11 := .split 0 0x0 1 8 (117554285930045) box17503_15_gram1143 box17503_15_gram1144
private theorem box17503_15_gram1142_checked : box17503_15_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1136_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1142_run box17503_15_gram1142_left_eq box17503_15_gram1142_right_eq box17503_15_gram1143_checked box17503_15_gram1144_checked

def box17503_15_gram1136 : Tree 11 := .split 1 0xa041 8 10 (-139702372770378) box17503_15_gram1137 box17503_15_gram1142
private theorem box17503_15_gram1136_checked : box17503_15_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1135_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1136_run box17503_15_gram1136_left_eq box17503_15_gram1136_right_eq box17503_15_gram1137_checked box17503_15_gram1142_checked

private def box17503_15_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1135_right.bind (run row17503Orientation.signs 4 0x908191a487a1a031))).map Grid.toRows)
private def box17503_15_gram1145_run0 : Option (Grid 11) := box17503_15_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1145_run0_eq : (box17503_15_gram1135_right.bind (run row17503Orientation.signs 4 0x908191a487a1a031)) = box17503_15_gram1145_run0 := by decide +kernel

private theorem box17503_15_gram1145_run : box17503_15_gram1135_right.bind (run row17503Orientation.signs 4 0x908191a487a1a031) = box17503_15_gram1145_run0 :=
  box17503_15_gram1145_run0_eq

private def box17503_15_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1145_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1145_left : Option (Grid 11) := box17503_15_gram1145_leftRows.map Grid.ofRows
private theorem box17503_15_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1145_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram1145_left := by decide +kernel

private def box17503_15_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1145_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1145_right : Option (Grid 11) := box17503_15_gram1145_rightRows.map Grid.ofRows
private theorem box17503_15_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1145_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram1145_right := by decide +kernel

private def box17503_15_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1145_left.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194605264a953a891a850a8a09882a5718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram1146_run0 : Option (Grid 11) := box17503_15_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1146_run0_eq : (box17503_15_gram1145_left.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194605264a953a891a850a8a09882a5718387a184a1a981a381a081)) = box17503_15_gram1146_run0 := by decide +kernel

private def box17503_15_gram1146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1146_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194605264a953a891a850a8))).map Grid.toRows)
private def box17503_15_gram1146_run8 : Option (Grid 11) := box17503_15_gram1146_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1146_run8_eq : (box17503_15_gram1146_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194605264a953a891a850a8)) = box17503_15_gram1146_run8 := by decide +kernel

private def box17503_15_gram1146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1146_run8.bind (run row17503Orientation.signs 4 0x6194648086716194))).map Grid.toRows)
private def box17503_15_gram1146_run16 : Option (Grid 11) := box17503_15_gram1146_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1146_run16_eq : (box17503_15_gram1146_run8.bind (run row17503Orientation.signs 4 0x6194648086716194)) = box17503_15_gram1146_run16 := by decide +kernel

private theorem box17503_15_gram1146_run : box17503_15_gram1145_left.bind (run row17503Orientation.signs 20 0x6194648086716194648086716194605264a953a891a850a8a09882a5718387a184a1a981a381a081) = box17503_15_gram1146_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x6194648086716194648086716194605264a953a891a850a8a09882a5718387a184a1a981a381a081 box17503_15_gram1146_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x6194648086716194648086716194605264a953a891a850a8 box17503_15_gram1146_run8_eq (box17503_15_gram1146_run16_eq))

private def box17503_15_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1146_run16 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1146_left : Option (Grid 11) := box17503_15_gram1146_leftRows.map Grid.ofRows
private theorem box17503_15_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1146_run16 0 0 1 8 (117554285930045) false = box17503_15_gram1146_left := by decide +kernel

private def box17503_15_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1146_run16 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1146_right : Option (Grid 11) := box17503_15_gram1146_rightRows.map Grid.ofRows
private theorem box17503_15_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1146_run16 0 0 1 8 (117554285930045) true = box17503_15_gram1146_right := by decide +kernel

private def box17503_15_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1146_left.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a384a1a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_15_gram1147_run0 : Option (Grid 11) := box17503_15_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1147_run0_eq : (box17503_15_gram1146_left.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a384a1a3819381a0819081408186718031)) = box17503_15_gram1147_run0 := by decide +kernel

private def box17503_15_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1147_run0.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a3))).map Grid.toRows)
private def box17503_15_gram1147_run8 : Option (Grid 11) := box17503_15_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1147_run8_eq : (box17503_15_gram1147_run0.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a3)) = box17503_15_gram1147_run8 := by decide +kernel

private def box17503_15_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1147_run8.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a142a14081a25142a084906480))).map Grid.toRows)
private def box17503_15_gram1147_run16 : Option (Grid 11) := box17503_15_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1147_run16_eq : (box17503_15_gram1147_run8.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a142a14081a25142a084906480)) = box17503_15_gram1147_run16 := by decide +kernel

private def box17503_15_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1147_run16.bind (run row17503Orientation.signs 6 0x829092808240842042969062))).map Grid.toRows)
private def box17503_15_gram1147_run24 : Option (Grid 11) := box17503_15_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1147_run24_eq : (box17503_15_gram1147_run16.bind (run row17503Orientation.signs 6 0x829092808240842042969062)) = box17503_15_gram1147_run24 := by decide +kernel

private theorem box17503_15_gram1147_run : box17503_15_gram1146_left.bind (run row17503Orientation.signs 30 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a384a1a3819381a0819081408186718031) = box17503_15_gram1147_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a384a1a3819381a0819081408186718031 box17503_15_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a3 box17503_15_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x829092808240842042969062605292a142a14081a25142a084906480 box17503_15_gram1147_run16_eq (box17503_15_gram1147_run24_eq)))

def box17503_15_gram1147 : Tree 11 := .close 30 0x829092808240842042969062605292a142a14081a25142a0849064802180215051a850a85198a098608495a384a1a3819381a0819081408186718031
private theorem box17503_15_gram1147_checked : box17503_15_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1146_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1147_run (by decide +kernel)

private def box17503_15_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1146_right.bind (run row17503Orientation.signs 8 0x9062605292a16081867165712180215061a975a891a851a850a85198a098608495a387a1a981a381a08190818031))).map Grid.toRows)
private def box17503_15_gram1148_run0 : Option (Grid 11) := box17503_15_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1148_run0_eq : (box17503_15_gram1146_right.bind (run row17503Orientation.signs 8 0x9062605292a16081867165712180215061a975a891a851a850a85198a098608495a387a1a981a381a08190818031)) = box17503_15_gram1148_run0 := by decide +kernel

private def box17503_15_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1148_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081867165712180215061a975a891a851a850a85198a098))).map Grid.toRows)
private def box17503_15_gram1148_run8 : Option (Grid 11) := box17503_15_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1148_run8_eq : (box17503_15_gram1148_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081867165712180215061a975a891a851a850a85198a098)) = box17503_15_gram1148_run8 := by decide +kernel

private def box17503_15_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1148_run8.bind (run row17503Orientation.signs 7 0x9062605292a16081867165712180))).map Grid.toRows)
private def box17503_15_gram1148_run16 : Option (Grid 11) := box17503_15_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1148_run16_eq : (box17503_15_gram1148_run8.bind (run row17503Orientation.signs 7 0x9062605292a16081867165712180)) = box17503_15_gram1148_run16 := by decide +kernel

private theorem box17503_15_gram1148_run : box17503_15_gram1146_right.bind (run row17503Orientation.signs 23 0x9062605292a16081867165712180215061a975a891a851a850a85198a098608495a387a1a981a381a08190818031) = box17503_15_gram1148_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9062605292a16081867165712180215061a975a891a851a850a85198a098608495a387a1a981a381a08190818031 box17503_15_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9062605292a16081867165712180215061a975a891a851a850a85198a098 box17503_15_gram1148_run8_eq (box17503_15_gram1148_run16_eq))

def box17503_15_gram1148 : Tree 11 := .close 23 0x9062605292a16081867165712180215061a975a891a851a850a85198a098608495a387a1a981a381a08190818031
private theorem box17503_15_gram1148_checked : box17503_15_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1146_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1148_run (by decide +kernel)

def box17503_15_gram1146 : Tree 11 := .split 20 0x6194648086716194648086716194605264a953a891a850a8a09882a5718387a184a1a981a381a081 1 8 (117554285930045) box17503_15_gram1147 box17503_15_gram1148
private theorem box17503_15_gram1146_checked : box17503_15_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1145_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1146_run box17503_15_gram1146_left_eq box17503_15_gram1146_right_eq box17503_15_gram1147_checked box17503_15_gram1148_checked

private def box17503_15_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1145_right.bind (run row17503Orientation.signs 1 0x86a7))).map Grid.toRows)
private def box17503_15_gram1149_run0 : Option (Grid 11) := box17503_15_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1149_run0_eq : (box17503_15_gram1145_right.bind (run row17503Orientation.signs 1 0x86a7)) = box17503_15_gram1149_run0 := by decide +kernel

private theorem box17503_15_gram1149_run : box17503_15_gram1145_right.bind (run row17503Orientation.signs 1 0x86a7) = box17503_15_gram1149_run0 :=
  box17503_15_gram1149_run0_eq

private def box17503_15_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1149_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1149_left : Option (Grid 11) := box17503_15_gram1149_leftRows.map Grid.ofRows
private theorem box17503_15_gram1149_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1149_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1149_left := by decide +kernel

private def box17503_15_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1149_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1149_right : Option (Grid 11) := box17503_15_gram1149_rightRows.map Grid.ofRows
private theorem box17503_15_gram1149_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1149_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1149_right := by decide +kernel

private def box17503_15_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1149_left.bind (run row17503Orientation.signs 8 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a2856052408182a0a98050a884a1a0818031))).map Grid.toRows)
private def box17503_15_gram1150_run0 : Option (Grid 11) := box17503_15_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1150_run0_eq : (box17503_15_gram1149_left.bind (run row17503Orientation.signs 8 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a2856052408182a0a98050a884a1a0818031)) = box17503_15_gram1150_run0 := by decide +kernel

private def box17503_15_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1150_run0.bind (run row17503Orientation.signs 8 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a285))).map Grid.toRows)
private def box17503_15_gram1150_run8 : Option (Grid 11) := box17503_15_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1150_run8_eq : (box17503_15_gram1150_run0.bind (run row17503Orientation.signs 8 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a285)) = box17503_15_gram1150_run8 := by decide +kernel

private def box17503_15_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1150_run8.bind (run row17503Orientation.signs 8 0x42966492648292a142a18671218082404296))).map Grid.toRows)
private def box17503_15_gram1150_run16 : Option (Grid 11) := box17503_15_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1150_run16_eq : (box17503_15_gram1150_run8.bind (run row17503Orientation.signs 8 0x42966492648292a142a18671218082404296)) = box17503_15_gram1150_run16 := by decide +kernel

private def box17503_15_gram1150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1150_run16.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_15_gram1150_run24 : Option (Grid 11) := box17503_15_gram1150_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1150_run24_eq : (box17503_15_gram1150_run16.bind (run row17503Orientation.signs 1 0x4296)) = box17503_15_gram1150_run24 := by decide +kernel

private theorem box17503_15_gram1150_run : box17503_15_gram1149_left.bind (run row17503Orientation.signs 25 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a2856052408182a0a98050a884a1a0818031) = box17503_15_gram1150_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a2856052408182a0a98050a884a1a0818031 box17503_15_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a285 box17503_15_gram1150_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x42966492648292a142a18671218082404296 box17503_15_gram1150_run16_eq (box17503_15_gram1150_run24_eq)))

def box17503_15_gram1150 : Tree 11 := .close 25 0x42966492648292a142a18671218082404296a285619492a182a042a021a06480a2856052408182a0a98050a884a1a0818031
private theorem box17503_15_gram1150_checked : box17503_15_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1149_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1150_run (by decide +kernel)

private def box17503_15_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1149_right.bind (run row17503Orientation.signs 8 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a7718387a184a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_15_gram1151_run0 : Option (Grid 11) := box17503_15_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1151_run0_eq : (box17503_15_gram1149_right.bind (run row17503Orientation.signs 8 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a7718387a184a1a3819381a081908140818031)) = box17503_15_gram1151_run0 := by decide +kernel

private def box17503_15_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1151_run0.bind (run row17503Orientation.signs 8 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a77183))).map Grid.toRows)
private def box17503_15_gram1151_run8 : Option (Grid 11) := box17503_15_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1151_run8_eq : (box17503_15_gram1151_run0.bind (run row17503Orientation.signs 8 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a77183)) = box17503_15_gram1151_run8 := by decide +kernel

private def box17503_15_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1151_run8.bind (run row17503Orientation.signs 8 0x867161946480867151986194648095a895a36052))).map Grid.toRows)
private def box17503_15_gram1151_run16 : Option (Grid 11) := box17503_15_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1151_run16_eq : (box17503_15_gram1151_run8.bind (run row17503Orientation.signs 8 0x867161946480867151986194648095a895a36052)) = box17503_15_gram1151_run16 := by decide +kernel

private def box17503_15_gram1151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1151_run16.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_15_gram1151_run24 : Option (Grid 11) := box17503_15_gram1151_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1151_run24_eq : (box17503_15_gram1151_run16.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_15_gram1151_run24 := by decide +kernel

private theorem box17503_15_gram1151_run : box17503_15_gram1149_right.bind (run row17503Orientation.signs 26 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a7718387a184a1a3819381a081908140818031) = box17503_15_gram1151_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a7718387a184a1a3819381a081908140818031 box17503_15_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a77183 box17503_15_gram1151_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x867161946480867151986194648095a895a36052 box17503_15_gram1151_run16_eq (box17503_15_gram1151_run24_eq)))

private def box17503_15_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1151_run24 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1151_left : Option (Grid 11) := box17503_15_gram1151_leftRows.map Grid.ofRows
private theorem box17503_15_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1151_run24 0 0 1 10 (145841692991968) false = box17503_15_gram1151_left := by decide +kernel

private def box17503_15_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1151_run24 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1151_right : Option (Grid 11) := box17503_15_gram1151_rightRows.map Grid.ofRows
private theorem box17503_15_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1151_run24 0 0 1 10 (145841692991968) true = box17503_15_gram1151_right := by decide +kernel

private def box17503_15_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1151_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480))).map Grid.toRows)
private def box17503_15_gram1152_run0 : Option (Grid 11) := box17503_15_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1152_run0_eq : (box17503_15_gram1151_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480)) = box17503_15_gram1152_run0 := by decide +kernel

private def box17503_15_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1152_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a8))).map Grid.toRows)
private def box17503_15_gram1152_run8 : Option (Grid 11) := box17503_15_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1152_run8_eq : (box17503_15_gram1152_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a8)) = box17503_15_gram1152_run8 := by decide +kernel

private def box17503_15_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1152_run8.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_15_gram1152_run16 : Option (Grid 11) := box17503_15_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1152_run16_eq : (box17503_15_gram1152_run8.bind (run row17503Orientation.signs 1 0x9062)) = box17503_15_gram1152_run16 := by decide +kernel

private theorem box17503_15_gram1152_run : box17503_15_gram1151_left.bind (run row17503Orientation.signs 17 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480) = box17503_15_gram1152_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480 box17503_15_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9062605292a16571a2512150652051a850a8 box17503_15_gram1152_run8_eq (box17503_15_gram1152_run16_eq))

def box17503_15_gram1152 : Tree 11 := .close 17 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480
private theorem box17503_15_gram1152_checked : box17503_15_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1151_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1152_run (by decide +kernel)

private def box17503_15_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1151_right.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8519891a46084718387a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram1153_run0 : Option (Grid 11) := box17503_15_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1153_run0_eq : (box17503_15_gram1151_right.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8519891a46084718387a184a1a381a081)) = box17503_15_gram1153_run0 := by decide +kernel

private def box17503_15_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1153_run0.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1153_run8 : Option (Grid 11) := box17503_15_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1153_run8_eq : (box17503_15_gram1153_run0.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8)) = box17503_15_gram1153_run8 := by decide +kernel

private def box17503_15_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1153_run8.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a25184906480))).map Grid.toRows)
private def box17503_15_gram1153_run16 : Option (Grid 11) := box17503_15_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1153_run16_eq : (box17503_15_gram1153_run8.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a25184906480)) = box17503_15_gram1153_run16 := by decide +kernel

private def box17503_15_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1153_run16.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a1))).map Grid.toRows)
private def box17503_15_gram1153_run24 : Option (Grid 11) := box17503_15_gram1153_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1153_run24_eq : (box17503_15_gram1153_run16.bind (run row17503Orientation.signs 8 0x605260816571869061306194608450439062605275a154a192a1)) = box17503_15_gram1153_run24 := by decide +kernel

private def box17503_15_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1153_run24.bind (run row17503Orientation.signs 5 0x60526081657186906130))).map Grid.toRows)
private def box17503_15_gram1153_run32 : Option (Grid 11) := box17503_15_gram1153_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1153_run32_eq : (box17503_15_gram1153_run24.bind (run row17503Orientation.signs 5 0x60526081657186906130)) = box17503_15_gram1153_run32 := by decide +kernel

private theorem box17503_15_gram1153_run : box17503_15_gram1151_right.bind (run row17503Orientation.signs 37 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8519891a46084718387a184a1a381a081) = box17503_15_gram1153_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8519891a46084718387a184a1a381a081 box17503_15_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8 box17503_15_gram1153_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a25184906480 box17503_15_gram1153_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x605260816571869061306194608450439062605275a154a192a1 box17503_15_gram1153_run24_eq (box17503_15_gram1153_run32_eq))))

def box17503_15_gram1153 : Tree 11 := .close 37 0x605260816571869061306194608450439062605275a154a192a143819081608140818671a2518490648063802150652061a953a891a851a850a8519891a46084718387a184a1a381a081
private theorem box17503_15_gram1153_checked : box17503_15_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1151_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1153_run (by decide +kernel)

def box17503_15_gram1151 : Tree 11 := .split 26 0x867161946480867151986194648095a895a36052a94175a853a891a850a8a09886a7718387a184a1a3819381a081908140818031 1 10 (145841692991968) box17503_15_gram1152 box17503_15_gram1153
private theorem box17503_15_gram1151_checked : box17503_15_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1149_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1151_run box17503_15_gram1151_left_eq box17503_15_gram1151_right_eq box17503_15_gram1152_checked box17503_15_gram1153_checked

def box17503_15_gram1149 : Tree 11 := .split 1 0x86a7 1 8 (117554285930045) box17503_15_gram1150 box17503_15_gram1151
private theorem box17503_15_gram1149_checked : box17503_15_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1145_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1149_run box17503_15_gram1149_left_eq box17503_15_gram1149_right_eq box17503_15_gram1150_checked box17503_15_gram1151_checked

def box17503_15_gram1145 : Tree 11 := .split 4 0x908191a487a1a031 8 10 (-139702372770378) box17503_15_gram1146 box17503_15_gram1149
private theorem box17503_15_gram1145_checked : box17503_15_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1135_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1145_run box17503_15_gram1145_left_eq box17503_15_gram1145_right_eq box17503_15_gram1146_checked box17503_15_gram1149_checked

def box17503_15_gram1135 : Tree 11 := .split 6 0x40819081903184a193818031 1 10 (139702372770378) box17503_15_gram1136 box17503_15_gram1145
private theorem box17503_15_gram1135_checked : box17503_15_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1134_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1135_run box17503_15_gram1135_left_eq box17503_15_gram1135_right_eq box17503_15_gram1136_checked box17503_15_gram1145_checked

private def box17503_15_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1134_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031))).map Grid.toRows)
private def box17503_15_gram1154_run0 : Option (Grid 11) := box17503_15_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1154_run0_eq : (box17503_15_gram1134_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031)) = box17503_15_gram1154_run0 := by decide +kernel

private theorem box17503_15_gram1154_run : box17503_15_gram1134_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031) = box17503_15_gram1154_run0 :=
  box17503_15_gram1154_run0_eq

private def box17503_15_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1154_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1154_left : Option (Grid 11) := box17503_15_gram1154_leftRows.map Grid.ofRows
private theorem box17503_15_gram1154_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1154_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1154_left := by decide +kernel

private def box17503_15_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1154_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1154_right : Option (Grid 11) := box17503_15_gram1154_rightRows.map Grid.ofRows
private theorem box17503_15_gram1154_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1154_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1154_right := by decide +kernel

private def box17503_15_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1154_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_15_gram1155_run0 : Option (Grid 11) := box17503_15_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1155_run0_eq : (box17503_15_gram1154_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_15_gram1155_run0 := by decide +kernel

private theorem box17503_15_gram1155_run : box17503_15_gram1154_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_15_gram1155_run0 :=
  box17503_15_gram1155_run0_eq

private def box17503_15_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1155_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1155_left : Option (Grid 11) := box17503_15_gram1155_leftRows.map Grid.ofRows
private theorem box17503_15_gram1155_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1155_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram1155_left := by decide +kernel

private def box17503_15_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1155_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1155_right : Option (Grid 11) := box17503_15_gram1155_rightRows.map Grid.ofRows
private theorem box17503_15_gram1155_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1155_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram1155_right := by decide +kernel

private def box17503_15_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1155_left.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a891a8a098a285718387a184a1a981a081))).map Grid.toRows)
private def box17503_15_gram1156_run0 : Option (Grid 11) := box17503_15_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1156_run0_eq : (box17503_15_gram1155_left.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a891a8a098a285718387a184a1a981a081)) = box17503_15_gram1156_run0 := by decide +kernel

private def box17503_15_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1156_run0.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a8))).map Grid.toRows)
private def box17503_15_gram1156_run8 : Option (Grid 11) := box17503_15_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1156_run8_eq : (box17503_15_gram1156_run0.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a8)) = box17503_15_gram1156_run8 := by decide +kernel

private def box17503_15_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1156_run8.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a1))).map Grid.toRows)
private def box17503_15_gram1156_run16 : Option (Grid 11) := box17503_15_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1156_run16_eq : (box17503_15_gram1156_run8.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a1)) = box17503_15_gram1156_run16 := by decide +kernel

private def box17503_15_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1156_run16.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a9))).map Grid.toRows)
private def box17503_15_gram1156_run24 : Option (Grid 11) := box17503_15_gram1156_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1156_run24_eq : (box17503_15_gram1156_run16.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a9)) = box17503_15_gram1156_run24 := by decide +kernel

private def box17503_15_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1156_run24.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a671867165715198))).map Grid.toRows)
private def box17503_15_gram1156_run32 : Option (Grid 11) := box17503_15_gram1156_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1156_run32_eq : (box17503_15_gram1156_run24.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a671867165715198)) = box17503_15_gram1156_run32 := by decide +kernel

private def box17503_15_gram1156_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1156_run32.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8))).map Grid.toRows)
private def box17503_15_gram1156_run40 : Option (Grid 11) := box17503_15_gram1156_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1156_run40_eq : (box17503_15_gram1156_run32.bind (run row17503Orientation.signs 8 0x90859062506292a150a16081657121a0869061306310a21090a8)) = box17503_15_gram1156_run40 := by decide +kernel

private def box17503_15_gram1156_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1156_run40.bind (run row17503Orientation.signs 5 0x90859062506292a150a1))).map Grid.toRows)
private def box17503_15_gram1156_run48 : Option (Grid 11) := box17503_15_gram1156_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1156_run48_eq : (box17503_15_gram1156_run40.bind (run row17503Orientation.signs 5 0x90859062506292a150a1)) = box17503_15_gram1156_run48 := by decide +kernel

private theorem box17503_15_gram1156_run : box17503_15_gram1155_left.bind (run row17503Orientation.signs 53 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a891a8a098a285718387a184a1a981a081) = box17503_15_gram1156_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a891a8a098a285718387a184a1a981a081 box17503_15_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a8 box17503_15_gram1156_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a1 box17503_15_gram1156_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a9 box17503_15_gram1156_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a671867165715198 box17503_15_gram1156_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x90859062506292a150a16081657121a0869061306310a21090a8 box17503_15_gram1156_run40_eq (box17503_15_gram1156_run48_eq))))))

def box17503_15_gram1156 : Tree 11 := .close 53 0x90859062506292a150a16081657121a0869061306310a21090a8a096608490626052a67186716571519850986194608475a18671903164a961a995a893a85198a697619495a397a192a140a19381a371a94164a995a875a853a891a8a098a285718387a184a1a981a081
private theorem box17503_15_gram1156_checked : box17503_15_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1155_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1156_run (by decide +kernel)

private def box17503_15_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1155_right.bind (run row17503Orientation.signs 4 0x619464a9a94153a8))).map Grid.toRows)
private def box17503_15_gram1157_run0 : Option (Grid 11) := box17503_15_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1157_run0_eq : (box17503_15_gram1155_right.bind (run row17503Orientation.signs 4 0x619464a9a94153a8)) = box17503_15_gram1157_run0 := by decide +kernel

private theorem box17503_15_gram1157_run : box17503_15_gram1155_right.bind (run row17503Orientation.signs 4 0x619464a9a94153a8) = box17503_15_gram1157_run0 :=
  box17503_15_gram1157_run0_eq

private def box17503_15_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1157_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1157_left : Option (Grid 11) := box17503_15_gram1157_leftRows.map Grid.ofRows
private theorem box17503_15_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1157_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1157_left := by decide +kernel

private def box17503_15_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1157_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1157_right : Option (Grid 11) := box17503_15_gram1157_rightRows.map Grid.ofRows
private theorem box17503_15_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1157_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1157_right := by decide +kernel

private def box17503_15_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1157_left.bind (run row17503Orientation.signs 8 0x4081849095a85198954354a143814081849051a8519895a384a1938190818031))).map Grid.toRows)
private def box17503_15_gram1158_run0 : Option (Grid 11) := box17503_15_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1158_run0_eq : (box17503_15_gram1157_left.bind (run row17503Orientation.signs 8 0x4081849095a85198954354a143814081849051a8519895a384a1938190818031)) = box17503_15_gram1158_run0 := by decide +kernel

private def box17503_15_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1158_run0.bind (run row17503Orientation.signs 8 0x4081849095a85198954354a143814081))).map Grid.toRows)
private def box17503_15_gram1158_run8 : Option (Grid 11) := box17503_15_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1158_run8_eq : (box17503_15_gram1158_run0.bind (run row17503Orientation.signs 8 0x4081849095a85198954354a143814081)) = box17503_15_gram1158_run8 := by decide +kernel

private theorem box17503_15_gram1158_run : box17503_15_gram1157_left.bind (run row17503Orientation.signs 16 0x4081849095a85198954354a143814081849051a8519895a384a1938190818031) = box17503_15_gram1158_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4081849095a85198954354a143814081849051a8519895a384a1938190818031 box17503_15_gram1158_run0_eq (box17503_15_gram1158_run8_eq)

private def box17503_15_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1158_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1158_left : Option (Grid 11) := box17503_15_gram1158_leftRows.map Grid.ofRows
private theorem box17503_15_gram1158_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1158_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1158_left := by decide +kernel

private def box17503_15_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1158_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1158_right : Option (Grid 11) := box17503_15_gram1158_rightRows.map Grid.ofRows
private theorem box17503_15_gram1158_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1158_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1158_right := by decide +kernel

private def box17503_15_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1158_left.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8718387a175a184a140a1a081a941a041))).map Grid.toRows)
private def box17503_15_gram1159_run0 : Option (Grid 11) := box17503_15_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1159_run0_eq : (box17503_15_gram1158_left.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8718387a175a184a140a1a081a941a041)) = box17503_15_gram1159_run0 := by decide +kernel

private def box17503_15_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1159_run0.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8))).map Grid.toRows)
private def box17503_15_gram1159_run8 : Option (Grid 11) := box17503_15_gram1159_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1159_run8_eq : (box17503_15_gram1159_run0.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8)) = box17503_15_gram1159_run8 := by decide +kernel

private def box17503_15_gram1159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1159_run8.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a1))).map Grid.toRows)
private def box17503_15_gram1159_run16 : Option (Grid 11) := box17503_15_gram1159_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1159_run16_eq : (box17503_15_gram1159_run8.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a1)) = box17503_15_gram1159_run16 := by decide +kernel

private def box17503_15_gram1159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1159_run16.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a2517251))).map Grid.toRows)
private def box17503_15_gram1159_run24 : Option (Grid 11) := box17503_15_gram1159_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1159_run24_eq : (box17503_15_gram1159_run16.bind (run row17503Orientation.signs 8 0x20969276609460849062605292a186716571a2517251)) = box17503_15_gram1159_run24 := by decide +kernel

private def box17503_15_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1159_run24.bind (run row17503Orientation.signs 3 0x209692766094))).map Grid.toRows)
private def box17503_15_gram1159_run32 : Option (Grid 11) := box17503_15_gram1159_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1159_run32_eq : (box17503_15_gram1159_run24.bind (run row17503Orientation.signs 3 0x209692766094)) = box17503_15_gram1159_run32 := by decide +kernel

private theorem box17503_15_gram1159_run : box17503_15_gram1158_left.bind (run row17503Orientation.signs 35 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8718387a175a184a140a1a081a941a041) = box17503_15_gram1159_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8718387a175a184a140a1a081a941a041 box17503_15_gram1159_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8 box17503_15_gram1159_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a1 box17503_15_gram1159_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x20969276609460849062605292a186716571a2517251 box17503_15_gram1159_run24_eq (box17503_15_gram1159_run32_eq))))

def box17503_15_gram1159 : Tree 11 := .close 35 0x20969276609460849062605292a186716571a251725121a064806120927661946084605297a175a18671a251725121a064a951a850a8718387a175a184a140a1a081a941a041
private theorem box17503_15_gram1159_checked : box17503_15_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1158_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1159_run (by decide +kernel)

private def box17503_15_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1158_right.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a851a8519891a4718387a184a1a381a941))).map Grid.toRows)
private def box17503_15_gram1160_run0 : Option (Grid 11) := box17503_15_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1160_run0_eq : (box17503_15_gram1158_right.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a851a8519891a4718387a184a1a381a941)) = box17503_15_gram1160_run0 := by decide +kernel

private def box17503_15_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1160_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a8))).map Grid.toRows)
private def box17503_15_gram1160_run8 : Option (Grid 11) := box17503_15_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1160_run8_eq : (box17503_15_gram1160_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a8)) = box17503_15_gram1160_run8 := by decide +kernel

private def box17503_15_gram1160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1160_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381))).map Grid.toRows)
private def box17503_15_gram1160_run16 : Option (Grid 11) := box17503_15_gram1160_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1160_run16_eq : (box17503_15_gram1160_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381)) = box17503_15_gram1160_run16 := by decide +kernel

private def box17503_15_gram1160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1160_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a9))).map Grid.toRows)
private def box17503_15_gram1160_run24 : Option (Grid 11) := box17503_15_gram1160_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1160_run24_eq : (box17503_15_gram1160_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a9)) = box17503_15_gram1160_run24 := by decide +kernel

private def box17503_15_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1160_run24.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a1))).map Grid.toRows)
private def box17503_15_gram1160_run32 : Option (Grid 11) := box17503_15_gram1160_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1160_run32_eq : (box17503_15_gram1160_run24.bind (run row17503Orientation.signs 8 0x6052608165718690613065205098619460849062605292a1)) = box17503_15_gram1160_run32 := by decide +kernel

private def box17503_15_gram1160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1160_run32.bind (run row17503Orientation.signs 4 0x6052608165718690))).map Grid.toRows)
private def box17503_15_gram1160_run40 : Option (Grid 11) := box17503_15_gram1160_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1160_run40_eq : (box17503_15_gram1160_run32.bind (run row17503Orientation.signs 4 0x6052608165718690)) = box17503_15_gram1160_run40 := by decide +kernel

private theorem box17503_15_gram1160_run : box17503_15_gram1158_right.bind (run row17503Orientation.signs 44 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a851a8519891a4718387a184a1a381a941) = box17503_15_gram1160_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a851a8519891a4718387a184a1a381a941 box17503_15_gram1160_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a8 box17503_15_gram1160_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381 box17503_15_gram1160_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a9 box17503_15_gram1160_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x6052608165718690613065205098619460849062605292a1 box17503_15_gram1160_run32_eq (box17503_15_gram1160_run40_eq)))))

def box17503_15_gram1160 : Tree 11 := .close 44 0x6052608165718690613065205098619460849062605292a14081867165716371a2518490215064a961a995a861946084504375a154a14381908140818671a94164a961a953a891a851a8519891a4718387a184a1a381a941
private theorem box17503_15_gram1160_checked : box17503_15_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1158_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1160_run (by decide +kernel)

def box17503_15_gram1158 : Tree 11 := .split 16 0x4081849095a85198954354a143814081849051a8519895a384a1938190818031 1 10 (133563052548788) box17503_15_gram1159 box17503_15_gram1160
private theorem box17503_15_gram1158_checked : box17503_15_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1157_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1158_run box17503_15_gram1158_left_eq box17503_15_gram1158_right_eq box17503_15_gram1159_checked box17503_15_gram1160_checked

private def box17503_15_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1157_right.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031))).map Grid.toRows)
private def box17503_15_gram1161_run0 : Option (Grid 11) := box17503_15_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1161_run0_eq : (box17503_15_gram1157_right.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031)) = box17503_15_gram1161_run0 := by decide +kernel

private def box17503_15_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1161_run0.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a1))).map Grid.toRows)
private def box17503_15_gram1161_run8 : Option (Grid 11) := box17503_15_gram1161_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1161_run8_eq : (box17503_15_gram1161_run0.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a1)) = box17503_15_gram1161_run8 := by decide +kernel

private def box17503_15_gram1161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1161_run8.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a8))).map Grid.toRows)
private def box17503_15_gram1161_run16 : Option (Grid 11) := box17503_15_gram1161_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1161_run16_eq : (box17503_15_gram1161_run8.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a8)) = box17503_15_gram1161_run16 := by decide +kernel

private def box17503_15_gram1161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1161_run16.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8))).map Grid.toRows)
private def box17503_15_gram1161_run24 : Option (Grid 11) := box17503_15_gram1161_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1161_run24_eq : (box17503_15_gram1161_run16.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8)) = box17503_15_gram1161_run24 := by decide +kernel

private def box17503_15_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1161_run24.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a08690648061205198))).map Grid.toRows)
private def box17503_15_gram1161_run32 : Option (Grid 11) := box17503_15_gram1161_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1161_run32_eq : (box17503_15_gram1161_run24.bind (run row17503Orientation.signs 8 0x86106194608461526052657121a08690648061205198)) = box17503_15_gram1161_run32 := by decide +kernel

private def box17503_15_gram1161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1161_run32.bind (run row17503Orientation.signs 3 0x861061946084))).map Grid.toRows)
private def box17503_15_gram1161_run40 : Option (Grid 11) := box17503_15_gram1161_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1161_run40_eq : (box17503_15_gram1161_run32.bind (run row17503Orientation.signs 3 0x861061946084)) = box17503_15_gram1161_run40 := by decide +kernel

private theorem box17503_15_gram1161_run : box17503_15_gram1157_right.bind (run row17503Orientation.signs 43 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031) = box17503_15_gram1161_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031 box17503_15_gram1161_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a1 box17503_15_gram1161_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a8 box17503_15_gram1161_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8 box17503_15_gram1161_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x86106194608461526052657121a08690648061205198 box17503_15_gram1161_run32_eq (box17503_15_gram1161_run40_eq)))))

def box17503_15_gram1161 : Tree 11 := .close 43 0x86106194608461526052657121a086906480612051986194605286716571a25164a961a995a8619475a1a94121a0849064a991a851a890a850a85198a09895a3718387a184a140a1a981a3819381a081908140818031
private theorem box17503_15_gram1161_checked : box17503_15_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1157_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1161_run (by decide +kernel)

def box17503_15_gram1157 : Tree 11 := .split 4 0x619464a9a94153a8 1 8 (141423225660397) box17503_15_gram1158 box17503_15_gram1161
private theorem box17503_15_gram1157_checked : box17503_15_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1155_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1157_run box17503_15_gram1157_left_eq box17503_15_gram1157_right_eq box17503_15_gram1158_checked box17503_15_gram1161_checked

def box17503_15_gram1155 : Tree 11 := .split 1 0xa371 8 10 (-139702372770378) box17503_15_gram1156 box17503_15_gram1157
private theorem box17503_15_gram1155_checked : box17503_15_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1154_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1155_run box17503_15_gram1155_left_eq box17503_15_gram1155_right_eq box17503_15_gram1156_checked box17503_15_gram1157_checked

private def box17503_15_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1154_right.bind (run row17503Orientation.signs 8 0x608486716371619464a961a995a392a150a18491a94153a891a891a451a4718387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_15_gram1162_run0 : Option (Grid 11) := box17503_15_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1162_run0_eq : (box17503_15_gram1154_right.bind (run row17503Orientation.signs 8 0x608486716371619464a961a995a392a150a18491a94153a891a891a451a4718387a184a140a1a081a371a031)) = box17503_15_gram1162_run0 := by decide +kernel

private def box17503_15_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1162_run0.bind (run row17503Orientation.signs 8 0x608486716371619464a961a995a392a150a18491a94153a891a891a4))).map Grid.toRows)
private def box17503_15_gram1162_run8 : Option (Grid 11) := box17503_15_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1162_run8_eq : (box17503_15_gram1162_run0.bind (run row17503Orientation.signs 8 0x608486716371619464a961a995a392a150a18491a94153a891a891a4)) = box17503_15_gram1162_run8 := by decide +kernel

private def box17503_15_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1162_run8.bind (run row17503Orientation.signs 6 0x608486716371619464a961a9))).map Grid.toRows)
private def box17503_15_gram1162_run16 : Option (Grid 11) := box17503_15_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1162_run16_eq : (box17503_15_gram1162_run8.bind (run row17503Orientation.signs 6 0x608486716371619464a961a9)) = box17503_15_gram1162_run16 := by decide +kernel

private theorem box17503_15_gram1162_run : box17503_15_gram1154_right.bind (run row17503Orientation.signs 22 0x608486716371619464a961a995a392a150a18491a94153a891a891a451a4718387a184a140a1a081a371a031) = box17503_15_gram1162_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x608486716371619464a961a995a392a150a18491a94153a891a891a451a4718387a184a140a1a081a371a031 box17503_15_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x608486716371619464a961a995a392a150a18491a94153a891a891a4 box17503_15_gram1162_run8_eq (box17503_15_gram1162_run16_eq))

private def box17503_15_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1162_run16 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1162_left : Option (Grid 11) := box17503_15_gram1162_leftRows.map Grid.ofRows
private theorem box17503_15_gram1162_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1162_run16 0 0 8 10 (-139702372770378) false = box17503_15_gram1162_left := by decide +kernel

private def box17503_15_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1162_run16 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1162_right : Option (Grid 11) := box17503_15_gram1162_rightRows.map Grid.ofRows
private theorem box17503_15_gram1162_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1162_run16 0 0 8 10 (-139702372770378) true = box17503_15_gram1162_right := by decide +kernel

private def box17503_15_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1162_left.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a891a851a850a887a1a981))).map Grid.toRows)
private def box17503_15_gram1163_run0 : Option (Grid 11) := box17503_15_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1163_run0_eq : (box17503_15_gram1162_left.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a891a851a850a887a1a981)) = box17503_15_gram1163_run0 := by decide +kernel

private def box17503_15_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1163_run0.bind (run row17503Orientation.signs 4 0x6052608186716571))).map Grid.toRows)
private def box17503_15_gram1163_run8 : Option (Grid 11) := box17503_15_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1163_run8_eq : (box17503_15_gram1163_run0.bind (run row17503Orientation.signs 4 0x6052608186716571)) = box17503_15_gram1163_run8 := by decide +kernel

private theorem box17503_15_gram1163_run : box17503_15_gram1162_left.bind (run row17503Orientation.signs 12 0x605260818671657181a961a975a891a851a850a887a1a981) = box17503_15_gram1163_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x605260818671657181a961a975a891a851a850a887a1a981 box17503_15_gram1163_run0_eq (box17503_15_gram1163_run8_eq)

def box17503_15_gram1163 : Tree 11 := .close 12 0x605260818671657181a961a975a891a851a850a887a1a981
private theorem box17503_15_gram1163_checked : box17503_15_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1162_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1163_run (by decide +kernel)

private def box17503_15_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1162_right.bind (run row17503Orientation.signs 8 0x908590625062605292a160818671657121506130631050986194608490625062605265716480638051986052657195a875a851a850a8))).map Grid.toRows)
private def box17503_15_gram1164_run0 : Option (Grid 11) := box17503_15_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1164_run0_eq : (box17503_15_gram1162_right.bind (run row17503Orientation.signs 8 0x908590625062605292a160818671657121506130631050986194608490625062605265716480638051986052657195a875a851a850a8)) = box17503_15_gram1164_run0 := by decide +kernel

private def box17503_15_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1164_run0.bind (run row17503Orientation.signs 8 0x908590625062605292a160818671657121506130631050986194608490625062605265716480))).map Grid.toRows)
private def box17503_15_gram1164_run8 : Option (Grid 11) := box17503_15_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1164_run8_eq : (box17503_15_gram1164_run0.bind (run row17503Orientation.signs 8 0x908590625062605292a160818671657121506130631050986194608490625062605265716480)) = box17503_15_gram1164_run8 := by decide +kernel

private def box17503_15_gram1164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1164_run8.bind (run row17503Orientation.signs 8 0x908590625062605292a1608186716571215061306310))).map Grid.toRows)
private def box17503_15_gram1164_run16 : Option (Grid 11) := box17503_15_gram1164_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1164_run16_eq : (box17503_15_gram1164_run8.bind (run row17503Orientation.signs 8 0x908590625062605292a1608186716571215061306310)) = box17503_15_gram1164_run16 := by decide +kernel

private def box17503_15_gram1164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1164_run16.bind (run row17503Orientation.signs 3 0x908590625062))).map Grid.toRows)
private def box17503_15_gram1164_run24 : Option (Grid 11) := box17503_15_gram1164_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1164_run24_eq : (box17503_15_gram1164_run16.bind (run row17503Orientation.signs 3 0x908590625062)) = box17503_15_gram1164_run24 := by decide +kernel

private theorem box17503_15_gram1164_run : box17503_15_gram1162_right.bind (run row17503Orientation.signs 27 0x908590625062605292a160818671657121506130631050986194608490625062605265716480638051986052657195a875a851a850a8) = box17503_15_gram1164_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x908590625062605292a160818671657121506130631050986194608490625062605265716480638051986052657195a875a851a850a8 box17503_15_gram1164_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x908590625062605292a160818671657121506130631050986194608490625062605265716480 box17503_15_gram1164_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x908590625062605292a1608186716571215061306310 box17503_15_gram1164_run16_eq (box17503_15_gram1164_run24_eq)))

def box17503_15_gram1164 : Tree 11 := .close 27 0x908590625062605292a160818671657121506130631050986194608490625062605265716480638051986052657195a875a851a850a8
private theorem box17503_15_gram1164_checked : box17503_15_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1162_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1164_run (by decide +kernel)

def box17503_15_gram1162 : Tree 11 := .split 22 0x608486716371619464a961a995a392a150a18491a94153a891a891a451a4718387a184a140a1a081a371a031 8 10 (-139702372770378) box17503_15_gram1163 box17503_15_gram1164
private theorem box17503_15_gram1162_checked : box17503_15_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1154_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1162_run box17503_15_gram1162_left_eq box17503_15_gram1162_right_eq box17503_15_gram1163_checked box17503_15_gram1164_checked

def box17503_15_gram1154 : Tree 11 := .split 7 0x9081903191a8718387a193818031 1 10 (139702372770378) box17503_15_gram1155 box17503_15_gram1162
private theorem box17503_15_gram1154_checked : box17503_15_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1134_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1154_run box17503_15_gram1154_left_eq box17503_15_gram1154_right_eq box17503_15_gram1155_checked box17503_15_gram1162_checked

def box17503_15_gram1134 : Tree 11 := .split 3 0x91a882a5a285 1 8 (129488755795221) box17503_15_gram1135 box17503_15_gram1154
theorem box17503_15_gram1134_checked : box17503_15_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1133_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1134_run box17503_15_gram1134_left_eq box17503_15_gram1134_right_eq box17503_15_gram1135_checked box17503_15_gram1154_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
