module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1047_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_14_gram1048_run0 : Option (Grid 11) := box17503_14_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1048_run0_eq : (box17503_14_gram1047_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_14_gram1048_run0 := by decide +kernel

private theorem box17503_14_gram1048_run : box17503_14_gram1047_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_14_gram1048_run0 :=
  box17503_14_gram1048_run0_eq

private def box17503_14_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1048_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1048_left : Option (Grid 11) := box17503_14_gram1048_leftRows.map Grid.ofRows
private theorem box17503_14_gram1048_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1048_run0 0 0 1 8 (128795131357800) false = box17503_14_gram1048_left := by decide +kernel

private def box17503_14_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1048_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1048_right : Option (Grid 11) := box17503_14_gram1048_rightRows.map Grid.ofRows
private theorem box17503_14_gram1048_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1048_run0 0 0 1 8 (128795131357800) true = box17503_14_gram1048_right := by decide +kernel

private def box17503_14_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1048_left.bind (run row17503Orientation.signs 5 0x4081903184a193818031))).map Grid.toRows)
private def box17503_14_gram1049_run0 : Option (Grid 11) := box17503_14_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1049_run0_eq : (box17503_14_gram1048_left.bind (run row17503Orientation.signs 5 0x4081903184a193818031)) = box17503_14_gram1049_run0 := by decide +kernel

private theorem box17503_14_gram1049_run : box17503_14_gram1048_left.bind (run row17503Orientation.signs 5 0x4081903184a193818031) = box17503_14_gram1049_run0 :=
  box17503_14_gram1049_run0_eq

private def box17503_14_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1049_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1049_left : Option (Grid 11) := box17503_14_gram1049_leftRows.map Grid.ofRows
private theorem box17503_14_gram1049_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1049_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1049_left := by decide +kernel

private def box17503_14_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1049_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1049_right : Option (Grid 11) := box17503_14_gram1049_rightRows.map Grid.ofRows
private theorem box17503_14_gram1049_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1049_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1049_right := by decide +kernel

private def box17503_14_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1049_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram1050_run0 : Option (Grid 11) := box17503_14_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1050_run0_eq : (box17503_14_gram1049_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram1050_run0 := by decide +kernel

private theorem box17503_14_gram1050_run : box17503_14_gram1049_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram1050_run0 :=
  box17503_14_gram1050_run0_eq

private def box17503_14_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1050_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1050_left : Option (Grid 11) := box17503_14_gram1050_leftRows.map Grid.ofRows
private theorem box17503_14_gram1050_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1050_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram1050_left := by decide +kernel

private def box17503_14_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1050_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1050_right : Option (Grid 11) := box17503_14_gram1050_rightRows.map Grid.ofRows
private theorem box17503_14_gram1050_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1050_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram1050_right := by decide +kernel

private def box17503_14_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1050_left.bind (run row17503Orientation.signs 5 0x82a5a285718387a184a1))).map Grid.toRows)
private def box17503_14_gram1051_run0 : Option (Grid 11) := box17503_14_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1051_run0_eq : (box17503_14_gram1050_left.bind (run row17503Orientation.signs 5 0x82a5a285718387a184a1)) = box17503_14_gram1051_run0 := by decide +kernel

private theorem box17503_14_gram1051_run : box17503_14_gram1050_left.bind (run row17503Orientation.signs 5 0x82a5a285718387a184a1) = box17503_14_gram1051_run0 :=
  box17503_14_gram1051_run0_eq

private def box17503_14_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1051_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1051_left : Option (Grid 11) := box17503_14_gram1051_leftRows.map Grid.ofRows
private theorem box17503_14_gram1051_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1051_run0 0 0 1 8 (116816701597386) false = box17503_14_gram1051_left := by decide +kernel

private def box17503_14_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1051_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1051_right : Option (Grid 11) := box17503_14_gram1051_rightRows.map Grid.ofRows
private theorem box17503_14_gram1051_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1051_run0 0 0 1 8 (116816701597386) true = box17503_14_gram1051_right := by decide +kernel

private def box17503_14_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1051_left.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980958050a8748384a14381a08190818031))).map Grid.toRows)
private def box17503_14_gram1052_run0 : Option (Grid 11) := box17503_14_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1052_run0_eq : (box17503_14_gram1051_left.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980958050a8748384a14381a08190818031)) = box17503_14_gram1052_run0 := by decide +kernel

private def box17503_14_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1052_run0.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980))).map Grid.toRows)
private def box17503_14_gram1052_run8 : Option (Grid 11) := box17503_14_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1052_run8_eq : (box17503_14_gram1052_run0.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980)) = box17503_14_gram1052_run8 := by decide +kernel

private def box17503_14_gram1052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1052_run8.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a06480))).map Grid.toRows)
private def box17503_14_gram1052_run16 : Option (Grid 11) := box17503_14_gram1052_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1052_run16_eq : (box17503_14_gram1052_run8.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a06480)) = box17503_14_gram1052_run16 := by decide +kernel

private def box17503_14_gram1052_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1052_run16.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a285619460946084))).map Grid.toRows)
private def box17503_14_gram1052_run24 : Option (Grid 11) := box17503_14_gram1052_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1052_run24_eq : (box17503_14_gram1052_run16.bind (run row17503Orientation.signs 8 0x6472746272a142a17261649021808240642061204296a285619460946084)) = box17503_14_gram1052_run24 := by decide +kernel

private def box17503_14_gram1052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1052_run24.bind (run row17503Orientation.signs 7 0x6472746272a142a1726164902180))).map Grid.toRows)
private def box17503_14_gram1052_run32 : Option (Grid 11) := box17503_14_gram1052_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1052_run32_eq : (box17503_14_gram1052_run24.bind (run row17503Orientation.signs 7 0x6472746272a142a1726164902180)) = box17503_14_gram1052_run32 := by decide +kernel

private theorem box17503_14_gram1052_run : box17503_14_gram1051_left.bind (run row17503Orientation.signs 39 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980958050a8748384a14381a08190818031) = box17503_14_gram1052_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980958050a8748384a14381a08190818031 box17503_14_gram1052_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980 box17503_14_gram1052_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a06480 box17503_14_gram1052_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x6472746272a142a17261649021808240642061204296a285619460946084 box17503_14_gram1052_run24_eq (box17503_14_gram1052_run32_eq))))

def box17503_14_gram1052 : Tree 11 := .close 39 0x6472746272a142a17261649021808240642061204296a28561946094608491a290a28692905292a142a182a064802180a285605274a1408182a042a0a980958050a8748384a14381a08190818031
private theorem box17503_14_gram1052_checked : box17503_14_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1051_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1052_run (by decide +kernel)

private def box17503_14_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1051_right.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a891a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_14_gram1053_run0 : Option (Grid 11) := box17503_14_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1053_run0_eq : (box17503_14_gram1051_right.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a891a8718387a184a1a381a08190818031)) = box17503_14_gram1053_run0 := by decide +kernel

private def box17503_14_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1053_run0.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a8))).map Grid.toRows)
private def box17503_14_gram1053_run8 : Option (Grid 11) := box17503_14_gram1053_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1053_run8_eq : (box17503_14_gram1053_run0.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a8)) = box17503_14_gram1053_run8 := by decide +kernel

private def box17503_14_gram1053_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1053_run8.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a85198))).map Grid.toRows)
private def box17503_14_gram1053_run16 : Option (Grid 11) := box17503_14_gram1053_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1053_run16_eq : (box17503_14_gram1053_run8.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a85198)) = box17503_14_gram1053_run16 := by decide +kernel

private def box17503_14_gram1053_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1053_run16.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a0))).map Grid.toRows)
private def box17503_14_gram1053_run24 : Option (Grid 11) := box17503_14_gram1053_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1053_run24_eq : (box17503_14_gram1053_run16.bind (run row17503Orientation.signs 8 0x54a1867161946480867161946480612060528671a04121a0)) = box17503_14_gram1053_run24 := by decide +kernel

private def box17503_14_gram1053_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1053_run24.bind (run row17503Orientation.signs 4 0x54a1867161946480))).map Grid.toRows)
private def box17503_14_gram1053_run32 : Option (Grid 11) := box17503_14_gram1053_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1053_run32_eq : (box17503_14_gram1053_run24.bind (run row17503Orientation.signs 4 0x54a1867161946480)) = box17503_14_gram1053_run32 := by decide +kernel

private theorem box17503_14_gram1053_run : box17503_14_gram1051_right.bind (run row17503Orientation.signs 36 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a891a8718387a184a1a381a08190818031) = box17503_14_gram1053_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a891a8718387a184a1a381a08190818031 box17503_14_gram1053_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a8 box17503_14_gram1053_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a85198 box17503_14_gram1053_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x54a1867161946480867161946480612060528671a04121a0 box17503_14_gram1053_run24_eq (box17503_14_gram1053_run32_eq))))

private def box17503_14_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1053_run32 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1053_left : Option (Grid 11) := box17503_14_gram1053_leftRows.map Grid.ofRows
private theorem box17503_14_gram1053_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1053_run32 0 0 1 10 (132860030457040) false = box17503_14_gram1053_left := by decide +kernel

private def box17503_14_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1053_run32 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1053_right : Option (Grid 11) := box17503_14_gram1053_rightRows.map Grid.ofRows
private theorem box17503_14_gram1053_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1053_run32 0 0 1 10 (132860030457040) true = box17503_14_gram1053_right := by decide +kernel

private def box17503_14_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1053_left.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a175a184a192a140a1a081425121a06480))).map Grid.toRows)
private def box17503_14_gram1054_run0 : Option (Grid 11) := box17503_14_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1054_run0_eq : (box17503_14_gram1053_left.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a175a184a192a140a1a081425121a06480)) = box17503_14_gram1054_run0 := by decide +kernel

private def box17503_14_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1054_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a1))).map Grid.toRows)
private def box17503_14_gram1054_run8 : Option (Grid 11) := box17503_14_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1054_run8_eq : (box17503_14_gram1054_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a1)) = box17503_14_gram1054_run8 := by decide +kernel

private def box17503_14_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1054_run8.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a25172512180215082406120))).map Grid.toRows)
private def box17503_14_gram1054_run16 : Option (Grid 11) := box17503_14_gram1054_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1054_run16_eq : (box17503_14_gram1054_run8.bind (run row17503Orientation.signs 8 0x51a2517275a1a2717261a25172512180215082406120)) = box17503_14_gram1054_run16 := by decide +kernel

private def box17503_14_gram1054_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1054_run16.bind (run row17503Orientation.signs 3 0x51a2517275a1))).map Grid.toRows)
private def box17503_14_gram1054_run24 : Option (Grid 11) := box17503_14_gram1054_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1054_run24_eq : (box17503_14_gram1054_run16.bind (run row17503Orientation.signs 3 0x51a2517275a1)) = box17503_14_gram1054_run24 := by decide +kernel

private theorem box17503_14_gram1054_run : box17503_14_gram1053_left.bind (run row17503Orientation.signs 27 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a175a184a192a140a1a081425121a06480) = box17503_14_gram1054_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a175a184a192a140a1a081425121a06480 box17503_14_gram1054_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a1 box17503_14_gram1054_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x51a2517275a1a2717261a25172512180215082406120 box17503_14_gram1054_run16_eq (box17503_14_gram1054_run24_eq)))

def box17503_14_gram1054 : Tree 11 := .close 27 0x51a2517275a1a2717261a2517251218021508240612051a850a8729642966194718397a187a175a184a192a140a1a081425121a06480
private theorem box17503_14_gram1054_checked : box17503_14_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1053_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1054_run (by decide +kernel)

private def box17503_14_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1053_right.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a461946084508454a3718387a175a184a1a381a9416480))).map Grid.toRows)
private def box17503_14_gram1055_run0 : Option (Grid 11) := box17503_14_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1055_run0_eq : (box17503_14_gram1053_right.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a461946084508454a3718387a175a184a1a381a9416480)) = box17503_14_gram1055_run0 := by decide +kernel

private def box17503_14_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1055_run0.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a4619460845084))).map Grid.toRows)
private def box17503_14_gram1055_run8 : Option (Grid 11) := box17503_14_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1055_run8_eq : (box17503_14_gram1055_run0.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a4619460845084)) = box17503_14_gram1055_run8 := by decide +kernel

private def box17503_14_gram1055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1055_run8.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1908165716371))).map Grid.toRows)
private def box17503_14_gram1055_run16 : Option (Grid 11) := box17503_14_gram1055_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1055_run16_eq : (box17503_14_gram1055_run8.bind (run row17503Orientation.signs 8 0x8630862086106310619460949062605292a1908165716371)) = box17503_14_gram1055_run16 := by decide +kernel

private def box17503_14_gram1055_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1055_run16.bind (run row17503Orientation.signs 4 0x8630862086106310))).map Grid.toRows)
private def box17503_14_gram1055_run24 : Option (Grid 11) := box17503_14_gram1055_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1055_run24_eq : (box17503_14_gram1055_run16.bind (run row17503Orientation.signs 4 0x8630862086106310)) = box17503_14_gram1055_run24 := by decide +kernel

private theorem box17503_14_gram1055_run : box17503_14_gram1053_right.bind (run row17503Orientation.signs 28 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a461946084508454a3718387a175a184a1a381a9416480) = box17503_14_gram1055_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a461946084508454a3718387a175a184a1a381a9416480 box17503_14_gram1055_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a4619460845084 box17503_14_gram1055_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8630862086106310619460949062605292a1908165716371 box17503_14_gram1055_run16_eq (box17503_14_gram1055_run24_eq)))

def box17503_14_gram1055 : Tree 11 := .close 28 0x8630862086106310619460949062605292a1908165716371648061a991a851a891a461946084508454a3718387a175a184a1a381a9416480
private theorem box17503_14_gram1055_checked : box17503_14_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1053_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1055_run (by decide +kernel)

def box17503_14_gram1053 : Tree 11 := .split 36 0x54a1867161946480867161946480612060528671a04121a050a861944081a041849064a951a8519895a3938143814081a941849075a853a891a8718387a184a1a381a08190818031 1 10 (132860030457040) box17503_14_gram1054 box17503_14_gram1055
private theorem box17503_14_gram1053_checked : box17503_14_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1051_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1053_run box17503_14_gram1053_left_eq box17503_14_gram1053_right_eq box17503_14_gram1054_checked box17503_14_gram1055_checked

def box17503_14_gram1051 : Tree 11 := .split 5 0x82a5a285718387a184a1 1 8 (116816701597386) box17503_14_gram1052 box17503_14_gram1053
private theorem box17503_14_gram1051_checked : box17503_14_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1050_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1051_run box17503_14_gram1051_left_eq box17503_14_gram1051_right_eq box17503_14_gram1052_checked box17503_14_gram1053_checked

private theorem box17503_14_gram1056_run : box17503_14_gram1050_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1050_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1050_right

private def box17503_14_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1050_right 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1056_left : Option (Grid 11) := box17503_14_gram1056_leftRows.map Grid.ofRows
private theorem box17503_14_gram1056_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1050_right 0 0 1 8 (116816701597386) false = box17503_14_gram1056_left := by decide +kernel

private def box17503_14_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1050_right 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1056_right : Option (Grid 11) := box17503_14_gram1056_rightRows.map Grid.ofRows
private theorem box17503_14_gram1056_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1050_right 0 0 1 8 (116816701597386) true = box17503_14_gram1056_right := by decide +kernel

private def box17503_14_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1056_left.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2905292a184a082a02180a28582a0a9809580215051a850a8a081908140818031))).map Grid.toRows)
private def box17503_14_gram1057_run0 : Option (Grid 11) := box17503_14_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1057_run0_eq : (box17503_14_gram1056_left.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2905292a184a082a02180a28582a0a9809580215051a850a8a081908140818031)) = box17503_14_gram1057_run0 := by decide +kernel

private def box17503_14_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1057_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2905292a184a082a02180a28582a0a980))).map Grid.toRows)
private def box17503_14_gram1057_run8 : Option (Grid 11) := box17503_14_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1057_run8_eq : (box17503_14_gram1057_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a28590a2905292a184a082a02180a28582a0a980)) = box17503_14_gram1057_run8 := by decide +kernel

private def box17503_14_gram1057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1057_run8.bind (run row17503Orientation.signs 5 0xa940a9204098a28590a2))).map Grid.toRows)
private def box17503_14_gram1057_run16 : Option (Grid 11) := box17503_14_gram1057_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1057_run16_eq : (box17503_14_gram1057_run8.bind (run row17503Orientation.signs 5 0xa940a9204098a28590a2)) = box17503_14_gram1057_run16 := by decide +kernel

private theorem box17503_14_gram1057_run : box17503_14_gram1056_left.bind (run row17503Orientation.signs 21 0xa940a9204098a28590a2905292a184a082a02180a28582a0a9809580215051a850a8a081908140818031) = box17503_14_gram1057_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa940a9204098a28590a2905292a184a082a02180a28582a0a9809580215051a850a8a081908140818031 box17503_14_gram1057_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a9204098a28590a2905292a184a082a02180a28582a0a980 box17503_14_gram1057_run8_eq (box17503_14_gram1057_run16_eq))

def box17503_14_gram1057 : Tree 11 := .close 21 0xa940a9204098a28590a2905292a184a082a02180a28582a0a9809580215051a850a8a081908140818031
private theorem box17503_14_gram1057_checked : box17503_14_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1056_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1057_run (by decide +kernel)

private def box17503_14_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1056_right.bind (run row17503Orientation.signs 8 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980958050a8718387a184a1a08190818031))).map Grid.toRows)
private def box17503_14_gram1058_run0 : Option (Grid 11) := box17503_14_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1058_run0_eq : (box17503_14_gram1056_right.bind (run row17503Orientation.signs 8 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980958050a8718387a184a1a08190818031)) = box17503_14_gram1058_run0 := by decide +kernel

private def box17503_14_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1058_run0.bind (run row17503Orientation.signs 8 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980))).map Grid.toRows)
private def box17503_14_gram1058_run8 : Option (Grid 11) := box17503_14_gram1058_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1058_run8_eq : (box17503_14_gram1058_run0.bind (run row17503Orientation.signs 8 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980)) = box17503_14_gram1058_run8 := by decide +kernel

private def box17503_14_gram1058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1058_run8.bind (run row17503Orientation.signs 8 0x2176619464906480918090a28692905292a172a12180))).map Grid.toRows)
private def box17503_14_gram1058_run16 : Option (Grid 11) := box17503_14_gram1058_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1058_run16_eq : (box17503_14_gram1058_run8.bind (run row17503Orientation.signs 8 0x2176619464906480918090a28692905292a172a12180)) = box17503_14_gram1058_run16 := by decide +kernel

private def box17503_14_gram1058_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1058_run16.bind (run row17503Orientation.signs 3 0x217661946490))).map Grid.toRows)
private def box17503_14_gram1058_run24 : Option (Grid 11) := box17503_14_gram1058_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1058_run24_eq : (box17503_14_gram1058_run16.bind (run row17503Orientation.signs 3 0x217661946490)) = box17503_14_gram1058_run24 := by decide +kernel

private theorem box17503_14_gram1058_run : box17503_14_gram1056_right.bind (run row17503Orientation.signs 27 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980958050a8718387a184a1a08190818031) = box17503_14_gram1058_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980958050a8718387a184a1a08190818031 box17503_14_gram1058_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980 box17503_14_gram1058_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619464906480918090a28692905292a172a12180 box17503_14_gram1058_run16_eq (box17503_14_gram1058_run24_eq)))

def box17503_14_gram1058 : Tree 11 := .close 27 0x2176619464906480918090a28692905292a172a12180a28582a021a0a2856052408182a0a980958050a8718387a184a1a08190818031
private theorem box17503_14_gram1058_checked : box17503_14_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1056_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1058_run (by decide +kernel)

def box17503_14_gram1056 : Tree 11 := .split 0 0x0 1 8 (116816701597386) box17503_14_gram1057 box17503_14_gram1058
private theorem box17503_14_gram1056_checked : box17503_14_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1050_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1056_run box17503_14_gram1056_left_eq box17503_14_gram1056_right_eq box17503_14_gram1057_checked box17503_14_gram1058_checked

def box17503_14_gram1050 : Tree 11 := .split 1 0xa041 8 10 (-139024183135517) box17503_14_gram1051 box17503_14_gram1056
private theorem box17503_14_gram1050_checked : box17503_14_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1049_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1050_run box17503_14_gram1050_left_eq box17503_14_gram1050_right_eq box17503_14_gram1051_checked box17503_14_gram1056_checked

private def box17503_14_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1049_right.bind (run row17503Orientation.signs 5 0xa0418490908191a451a4))).map Grid.toRows)
private def box17503_14_gram1059_run0 : Option (Grid 11) := box17503_14_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1059_run0_eq : (box17503_14_gram1049_right.bind (run row17503Orientation.signs 5 0xa0418490908191a451a4)) = box17503_14_gram1059_run0 := by decide +kernel

private theorem box17503_14_gram1059_run : box17503_14_gram1049_right.bind (run row17503Orientation.signs 5 0xa0418490908191a451a4) = box17503_14_gram1059_run0 :=
  box17503_14_gram1059_run0_eq

private def box17503_14_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1059_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1059_left : Option (Grid 11) := box17503_14_gram1059_leftRows.map Grid.ofRows
private theorem box17503_14_gram1059_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1059_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram1059_left := by decide +kernel

private def box17503_14_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1059_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1059_right : Option (Grid 11) := box17503_14_gram1059_rightRows.map Grid.ofRows
private theorem box17503_14_gram1059_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1059_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram1059_right := by decide +kernel

private def box17503_14_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1059_left.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a961a96052a94153a891a850a8a09882a5718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram1060_run0 : Option (Grid 11) := box17503_14_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1060_run0_eq : (box17503_14_gram1059_left.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a961a96052a94153a891a850a8a09882a5718387a184a1a081)) = box17503_14_gram1060_run0 := by decide +kernel

private def box17503_14_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1060_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a961a96052a94153a8))).map Grid.toRows)
private def box17503_14_gram1060_run8 : Option (Grid 11) := box17503_14_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1060_run8_eq : (box17503_14_gram1060_run0.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464a961a96052a94153a8)) = box17503_14_gram1060_run8 := by decide +kernel

private def box17503_14_gram1060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1060_run8.bind (run row17503Orientation.signs 5 0x86716194648086716194))).map Grid.toRows)
private def box17503_14_gram1060_run16 : Option (Grid 11) := box17503_14_gram1060_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1060_run16_eq : (box17503_14_gram1060_run8.bind (run row17503Orientation.signs 5 0x86716194648086716194)) = box17503_14_gram1060_run16 := by decide +kernel

private theorem box17503_14_gram1060_run : box17503_14_gram1059_left.bind (run row17503Orientation.signs 21 0x8671619464808671619464808671619464a961a96052a94153a891a850a8a09882a5718387a184a1a081) = box17503_14_gram1060_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8671619464808671619464808671619464a961a96052a94153a891a850a8a09882a5718387a184a1a081 box17503_14_gram1060_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8671619464808671619464808671619464a961a96052a94153a8 box17503_14_gram1060_run8_eq (box17503_14_gram1060_run16_eq))

private def box17503_14_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1060_run16 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1060_left : Option (Grid 11) := box17503_14_gram1060_leftRows.map Grid.ofRows
private theorem box17503_14_gram1060_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1060_run16 0 0 1 8 (116816701597386) false = box17503_14_gram1060_left := by decide +kernel

private def box17503_14_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1060_run16 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1060_right : Option (Grid 11) := box17503_14_gram1060_rightRows.map Grid.ofRows
private theorem box17503_14_gram1060_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1060_run16 0 0 1 8 (116816701597386) true = box17503_14_gram1060_right := by decide +kernel

private def box17503_14_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1060_left.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a14281408142a084906480218050a8a098608484a1a0819081408186718031))).map Grid.toRows)
private def box17503_14_gram1061_run0 : Option (Grid 11) := box17503_14_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1061_run0_eq : (box17503_14_gram1060_left.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a14281408142a084906480218050a8a098608484a1a0819081408186718031)) = box17503_14_gram1061_run0 := by decide +kernel

private def box17503_14_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1061_run0.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a14281408142a084906480218050a8))).map Grid.toRows)
private def box17503_14_gram1061_run8 : Option (Grid 11) := box17503_14_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1061_run8_eq : (box17503_14_gram1061_run0.bind (run row17503Orientation.signs 8 0x829092808240842042969062605292a14281408142a084906480218050a8)) = box17503_14_gram1061_run8 := by decide +kernel

private def box17503_14_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1061_run8.bind (run row17503Orientation.signs 7 0x8290928082408420429690626052))).map Grid.toRows)
private def box17503_14_gram1061_run16 : Option (Grid 11) := box17503_14_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1061_run16_eq : (box17503_14_gram1061_run8.bind (run row17503Orientation.signs 7 0x8290928082408420429690626052)) = box17503_14_gram1061_run16 := by decide +kernel

private theorem box17503_14_gram1061_run : box17503_14_gram1060_left.bind (run row17503Orientation.signs 23 0x829092808240842042969062605292a14281408142a084906480218050a8a098608484a1a0819081408186718031) = box17503_14_gram1061_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x829092808240842042969062605292a14281408142a084906480218050a8a098608484a1a0819081408186718031 box17503_14_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x829092808240842042969062605292a14281408142a084906480218050a8 box17503_14_gram1061_run8_eq (box17503_14_gram1061_run16_eq))

def box17503_14_gram1061 : Tree 11 := .close 23 0x829092808240842042969062605292a14281408142a084906480218050a8a098608484a1a0819081408186718031
private theorem box17503_14_gram1061_checked : box17503_14_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1060_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1061_run (by decide +kernel)

private def box17503_14_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1060_right.bind (run row17503Orientation.signs 8 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a184a1a981a3819381a081908180316480))).map Grid.toRows)
private def box17503_14_gram1062_run0 : Option (Grid 11) := box17503_14_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1062_run0_eq : (box17503_14_gram1060_right.bind (run row17503Orientation.signs 8 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a184a1a981a3819381a081908180316480)) = box17503_14_gram1062_run0 := by decide +kernel

private def box17503_14_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1062_run0.bind (run row17503Orientation.signs 8 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a1))).map Grid.toRows)
private def box17503_14_gram1062_run8 : Option (Grid 11) := box17503_14_gram1062_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1062_run8_eq : (box17503_14_gram1062_run0.bind (run row17503Orientation.signs 8 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a1)) = box17503_14_gram1062_run8 := by decide +kernel

private def box17503_14_gram1062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1062_run8.bind (run row17503Orientation.signs 8 0x9062605292a160818671657121802150652061a975a891a851a8))).map Grid.toRows)
private def box17503_14_gram1062_run16 : Option (Grid 11) := box17503_14_gram1062_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1062_run16_eq : (box17503_14_gram1062_run8.bind (run row17503Orientation.signs 8 0x9062605292a160818671657121802150652061a975a891a851a8)) = box17503_14_gram1062_run16 := by decide +kernel

private def box17503_14_gram1062_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1062_run16.bind (run row17503Orientation.signs 5 0x9062605292a160818671))).map Grid.toRows)
private def box17503_14_gram1062_run24 : Option (Grid 11) := box17503_14_gram1062_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1062_run24_eq : (box17503_14_gram1062_run16.bind (run row17503Orientation.signs 5 0x9062605292a160818671)) = box17503_14_gram1062_run24 := by decide +kernel

private theorem box17503_14_gram1062_run : box17503_14_gram1060_right.bind (run row17503Orientation.signs 29 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a184a1a981a3819381a081908180316480) = box17503_14_gram1062_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a184a1a981a3819381a081908180316480 box17503_14_gram1062_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a1 box17503_14_gram1062_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a160818671657121802150652061a975a891a851a8 box17503_14_gram1062_run16_eq (box17503_14_gram1062_run24_eq)))

def box17503_14_gram1062 : Tree 11 := .close 29 0x9062605292a160818671657121802150652061a975a891a851a850a85198a0986194608495a3718387a184a1a981a3819381a081908180316480
private theorem box17503_14_gram1062_checked : box17503_14_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1060_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1062_run (by decide +kernel)

def box17503_14_gram1060 : Tree 11 := .split 21 0x8671619464808671619464808671619464a961a96052a94153a891a850a8a09882a5718387a184a1a081 1 8 (116816701597386) box17503_14_gram1061 box17503_14_gram1062
private theorem box17503_14_gram1060_checked : box17503_14_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1059_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1060_run box17503_14_gram1060_left_eq box17503_14_gram1060_right_eq box17503_14_gram1061_checked box17503_14_gram1062_checked

private theorem box17503_14_gram1063_run : box17503_14_gram1059_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1059_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1059_right

private def box17503_14_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1059_right 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1063_left : Option (Grid 11) := box17503_14_gram1063_leftRows.map Grid.ofRows
private theorem box17503_14_gram1063_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1059_right 0 0 1 8 (116816701597386) false = box17503_14_gram1063_left := by decide +kernel

private def box17503_14_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1059_right 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1063_right : Option (Grid 11) := box17503_14_gram1063_rightRows.map Grid.ofRows
private theorem box17503_14_gram1063_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1059_right 0 0 1 8 (116816701597386) true = box17503_14_gram1063_right := by decide +kernel

private def box17503_14_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1063_left.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031))).map Grid.toRows)
private def box17503_14_gram1064_run0 : Option (Grid 11) := box17503_14_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1064_run0_eq : (box17503_14_gram1063_left.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031)) = box17503_14_gram1064_run0 := by decide +kernel

private def box17503_14_gram1064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1064_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0))).map Grid.toRows)
private def box17503_14_gram1064_run8 : Option (Grid 11) := box17503_14_gram1064_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1064_run8_eq : (box17503_14_gram1064_run0.bind (run row17503Orientation.signs 8 0xa9419180a920a28590a2905292a182a02180a28582a0)) = box17503_14_gram1064_run8 := by decide +kernel

private def box17503_14_gram1064_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1064_run8.bind (run row17503Orientation.signs 3 0xa9419180a920))).map Grid.toRows)
private def box17503_14_gram1064_run16 : Option (Grid 11) := box17503_14_gram1064_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1064_run16_eq : (box17503_14_gram1064_run8.bind (run row17503Orientation.signs 3 0xa9419180a920)) = box17503_14_gram1064_run16 := by decide +kernel

private theorem box17503_14_gram1064_run : box17503_14_gram1063_left.bind (run row17503Orientation.signs 19 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031) = box17503_14_gram1064_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031 box17503_14_gram1064_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa9419180a920a28590a2905292a182a02180a28582a0 box17503_14_gram1064_run8_eq (box17503_14_gram1064_run16_eq))

def box17503_14_gram1064 : Tree 11 := .close 19 0xa9419180a920a28590a2905292a182a02180a28582a0a9809580215051a850a8a08190818031
private theorem box17503_14_gram1064_checked : box17503_14_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1063_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1064_run (by decide +kernel)

private def box17503_14_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1063_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a09886a7718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_14_gram1065_run0 : Option (Grid 11) := box17503_14_gram1065_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1065_run0_eq : (box17503_14_gram1063_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a09886a7718387a184a1a381a08190818031)) = box17503_14_gram1065_run0 := by decide +kernel

private def box17503_14_gram1065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1065_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a098))).map Grid.toRows)
private def box17503_14_gram1065_run8 : Option (Grid 11) := box17503_14_gram1065_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1065_run8_eq : (box17503_14_gram1065_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a098)) = box17503_14_gram1065_run8 := by decide +kernel

private def box17503_14_gram1065_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1065_run8.bind (run row17503Orientation.signs 8 0x867161946480867161946480519895a360529381))).map Grid.toRows)
private def box17503_14_gram1065_run16 : Option (Grid 11) := box17503_14_gram1065_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1065_run16_eq : (box17503_14_gram1065_run8.bind (run row17503Orientation.signs 8 0x867161946480867161946480519895a360529381)) = box17503_14_gram1065_run16 := by decide +kernel

private def box17503_14_gram1065_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1065_run16.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_14_gram1065_run24 : Option (Grid 11) := box17503_14_gram1065_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1065_run24_eq : (box17503_14_gram1065_run16.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_14_gram1065_run24 := by decide +kernel

private theorem box17503_14_gram1065_run : box17503_14_gram1063_right.bind (run row17503Orientation.signs 26 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a09886a7718387a184a1a381a08190818031) = box17503_14_gram1065_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a09886a7718387a184a1a381a08190818031 box17503_14_gram1065_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a098 box17503_14_gram1065_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x867161946480867161946480519895a360529381 box17503_14_gram1065_run16_eq (box17503_14_gram1065_run24_eq)))

private def box17503_14_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1065_run24 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1065_left : Option (Grid 11) := box17503_14_gram1065_leftRows.map Grid.ofRows
private theorem box17503_14_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1065_run24 0 0 1 10 (145188335813993) false = box17503_14_gram1065_left := by decide +kernel

private def box17503_14_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1065_run24 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1065_right : Option (Grid 11) := box17503_14_gram1065_rightRows.map Grid.ofRows
private theorem box17503_14_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1065_run24 0 0 1 10 (145188335813993) true = box17503_14_gram1065_right := by decide +kernel

private def box17503_14_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1065_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480))).map Grid.toRows)
private def box17503_14_gram1066_run0 : Option (Grid 11) := box17503_14_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1066_run0_eq : (box17503_14_gram1065_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480)) = box17503_14_gram1066_run0 := by decide +kernel

private def box17503_14_gram1066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1066_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a8))).map Grid.toRows)
private def box17503_14_gram1066_run8 : Option (Grid 11) := box17503_14_gram1066_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1066_run8_eq : (box17503_14_gram1066_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652051a850a8)) = box17503_14_gram1066_run8 := by decide +kernel

private def box17503_14_gram1066_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1066_run8.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_14_gram1066_run16 : Option (Grid 11) := box17503_14_gram1066_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1066_run16_eq : (box17503_14_gram1066_run8.bind (run row17503Orientation.signs 1 0x9062)) = box17503_14_gram1066_run16 := by decide +kernel

private theorem box17503_14_gram1066_run : box17503_14_gram1065_left.bind (run row17503Orientation.signs 17 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480) = box17503_14_gram1066_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480 box17503_14_gram1066_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9062605292a16571a2512150652051a850a8 box17503_14_gram1066_run8_eq (box17503_14_gram1066_run16_eq))

def box17503_14_gram1066 : Tree 11 := .close 17 0x9062605292a16571a2512150652051a850a861a4608475a184a140a1a681a0816480
private theorem box17503_14_gram1066_checked : box17503_14_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1065_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1066_run (by decide +kernel)

private def box17503_14_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1065_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a850a8519891a46084718387a1a381a081))).map Grid.toRows)
private def box17503_14_gram1067_run0 : Option (Grid 11) := box17503_14_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1067_run0_eq : (box17503_14_gram1065_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a850a8519891a46084718387a1a381a081)) = box17503_14_gram1067_run0 := by decide +kernel

private def box17503_14_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1067_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1067_run8 : Option (Grid 11) := box17503_14_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1067_run8_eq : (box17503_14_gram1067_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a8)) = box17503_14_gram1067_run8 := by decide +kernel

private def box17503_14_gram1067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1067_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a14381))).map Grid.toRows)
private def box17503_14_gram1067_run16 : Option (Grid 11) := box17503_14_gram1067_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1067_run16_eq : (box17503_14_gram1067_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a14381)) = box17503_14_gram1067_run16 := by decide +kernel

private def box17503_14_gram1067_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1067_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a461946084))).map Grid.toRows)
private def box17503_14_gram1067_run24 : Option (Grid 11) := box17503_14_gram1067_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1067_run24_eq : (box17503_14_gram1067_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a2518690215061a9519891a461946084)) = box17503_14_gram1067_run24 := by decide +kernel

private def box17503_14_gram1067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1067_run24.bind (run row17503Orientation.signs 5 0x9062605292a160816571))).map Grid.toRows)
private def box17503_14_gram1067_run32 : Option (Grid 11) := box17503_14_gram1067_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1067_run32_eq : (box17503_14_gram1067_run24.bind (run row17503Orientation.signs 5 0x9062605292a160816571)) = box17503_14_gram1067_run32 := by decide +kernel

private theorem box17503_14_gram1067_run : box17503_14_gram1065_right.bind (run row17503Orientation.signs 37 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a850a8519891a46084718387a1a381a081) = box17503_14_gram1067_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a850a8519891a46084718387a1a381a081 box17503_14_gram1067_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a8 box17503_14_gram1067_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a14381 box17503_14_gram1067_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a160816571a2518690215061a9519891a461946084 box17503_14_gram1067_run24_eq (box17503_14_gram1067_run32_eq))))

def box17503_14_gram1067 : Tree 11 := .close 37 0x9062605292a160816571a2518690215061a9519891a46194608495a350439062605275a154a192a1438190818671a9416480215053a891a851a850a8519891a46084718387a1a381a081
private theorem box17503_14_gram1067_checked : box17503_14_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1065_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1067_run (by decide +kernel)

def box17503_14_gram1065 : Tree 11 := .split 26 0x867161946480867161946480519895a3605293814081a941849075a853a891a850a8a09886a7718387a184a1a381a08190818031 1 10 (145188335813993) box17503_14_gram1066 box17503_14_gram1067
private theorem box17503_14_gram1065_checked : box17503_14_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1063_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1065_run box17503_14_gram1065_left_eq box17503_14_gram1065_right_eq box17503_14_gram1066_checked box17503_14_gram1067_checked

def box17503_14_gram1063 : Tree 11 := .split 0 0x0 1 8 (116816701597386) box17503_14_gram1064 box17503_14_gram1065
private theorem box17503_14_gram1063_checked : box17503_14_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1059_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1063_run box17503_14_gram1063_left_eq box17503_14_gram1063_right_eq box17503_14_gram1064_checked box17503_14_gram1065_checked

def box17503_14_gram1059 : Tree 11 := .split 5 0xa0418490908191a451a4 8 10 (-139024183135517) box17503_14_gram1060 box17503_14_gram1063
private theorem box17503_14_gram1059_checked : box17503_14_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1049_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1059_run box17503_14_gram1059_left_eq box17503_14_gram1059_right_eq box17503_14_gram1060_checked box17503_14_gram1063_checked

def box17503_14_gram1049 : Tree 11 := .split 5 0x4081903184a193818031 1 10 (139024183135517) box17503_14_gram1050 box17503_14_gram1059
private theorem box17503_14_gram1049_checked : box17503_14_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1048_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1049_run box17503_14_gram1049_left_eq box17503_14_gram1049_right_eq box17503_14_gram1050_checked box17503_14_gram1059_checked

private def box17503_14_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1048_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031))).map Grid.toRows)
private def box17503_14_gram1068_run0 : Option (Grid 11) := box17503_14_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1068_run0_eq : (box17503_14_gram1048_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031)) = box17503_14_gram1068_run0 := by decide +kernel

private theorem box17503_14_gram1068_run : box17503_14_gram1048_right.bind (run row17503Orientation.signs 7 0x9081903191a8718387a193818031) = box17503_14_gram1068_run0 :=
  box17503_14_gram1068_run0_eq

private def box17503_14_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1068_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1068_left : Option (Grid 11) := box17503_14_gram1068_leftRows.map Grid.ofRows
private theorem box17503_14_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1068_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1068_left := by decide +kernel

private def box17503_14_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1068_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1068_right : Option (Grid 11) := box17503_14_gram1068_rightRows.map Grid.ofRows
private theorem box17503_14_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1068_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1068_right := by decide +kernel

private def box17503_14_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1068_left.bind (run row17503Orientation.signs 6 0x54a1438153a851a884a1a371))).map Grid.toRows)
private def box17503_14_gram1069_run0 : Option (Grid 11) := box17503_14_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1069_run0_eq : (box17503_14_gram1068_left.bind (run row17503Orientation.signs 6 0x54a1438153a851a884a1a371)) = box17503_14_gram1069_run0 := by decide +kernel

private theorem box17503_14_gram1069_run : box17503_14_gram1068_left.bind (run row17503Orientation.signs 6 0x54a1438153a851a884a1a371) = box17503_14_gram1069_run0 :=
  box17503_14_gram1069_run0_eq

private def box17503_14_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1069_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1069_left : Option (Grid 11) := box17503_14_gram1069_leftRows.map Grid.ofRows
private theorem box17503_14_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1069_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram1069_left := by decide +kernel

private def box17503_14_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1069_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1069_right : Option (Grid 11) := box17503_14_gram1069_rightRows.map Grid.ofRows
private theorem box17503_14_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1069_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram1069_right := by decide +kernel

private def box17503_14_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1069_left.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a850a8a0987183504387a184a140a1a081))).map Grid.toRows)
private def box17503_14_gram1070_run0 : Option (Grid 11) := box17503_14_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1070_run0_eq : (box17503_14_gram1069_left.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a850a8a0987183504387a184a140a1a081)) = box17503_14_gram1070_run0 := by decide +kernel

private def box17503_14_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1070_run0.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a8))).map Grid.toRows)
private def box17503_14_gram1070_run8 : Option (Grid 11) := box17503_14_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1070_run8_eq : (box17503_14_gram1070_run0.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a8)) = box17503_14_gram1070_run8 := by decide +kernel

private def box17503_14_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1070_run8.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a85198))).map Grid.toRows)
private def box17503_14_gram1070_run16 : Option (Grid 11) := box17503_14_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1070_run16_eq : (box17503_14_gram1070_run8.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a85198)) = box17503_14_gram1070_run16 := by decide +kernel

private def box17503_14_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1070_run16.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198))).map Grid.toRows)
private def box17503_14_gram1070_run24 : Option (Grid 11) := box17503_14_gram1070_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1070_run24_eq : (box17503_14_gram1070_run16.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198)) = box17503_14_gram1070_run24 := by decide +kernel

private def box17503_14_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1070_run24.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690))).map Grid.toRows)
private def box17503_14_gram1070_run32 : Option (Grid 11) := box17503_14_gram1070_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1070_run32_eq : (box17503_14_gram1070_run24.bind (run row17503Orientation.signs 8 0x605265a16081a67186906180613063106194608490626052657163718690)) = box17503_14_gram1070_run32 := by decide +kernel

private def box17503_14_gram1070_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1070_run32.bind (run row17503Orientation.signs 7 0x605265a16081a671869061806130))).map Grid.toRows)
private def box17503_14_gram1070_run40 : Option (Grid 11) := box17503_14_gram1070_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1070_run40_eq : (box17503_14_gram1070_run32.bind (run row17503Orientation.signs 7 0x605265a16081a671869061806130)) = box17503_14_gram1070_run40 := by decide +kernel

private theorem box17503_14_gram1070_run : box17503_14_gram1069_left.bind (run row17503Orientation.signs 47 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a850a8a0987183504387a184a140a1a081) = box17503_14_gram1070_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a850a8a0987183504387a184a140a1a081 box17503_14_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a8 box17503_14_gram1070_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a85198 box17503_14_gram1070_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198 box17503_14_gram1070_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x605265a16081a67186906180613063106194608490626052657163718690 box17503_14_gram1070_run32_eq (box17503_14_gram1070_run40_eq)))))

def box17503_14_gram1070 : Tree 11 := .close 47 0x605265a16081a67186906180613063106194608490626052657163718690648063806084605275a1867165715198619475a1903164a961a995a893a8519895a392a140a19381a371a94191a851a850a8a0987183504387a184a140a1a081
private theorem box17503_14_gram1070_checked : box17503_14_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1069_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1070_run (by decide +kernel)

private def box17503_14_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1069_right.bind (run row17503Orientation.signs 4 0x619464a9a94153a8))).map Grid.toRows)
private def box17503_14_gram1071_run0 : Option (Grid 11) := box17503_14_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1071_run0_eq : (box17503_14_gram1069_right.bind (run row17503Orientation.signs 4 0x619464a9a94153a8)) = box17503_14_gram1071_run0 := by decide +kernel

private theorem box17503_14_gram1071_run : box17503_14_gram1069_right.bind (run row17503Orientation.signs 4 0x619464a9a94153a8) = box17503_14_gram1071_run0 :=
  box17503_14_gram1071_run0_eq

private def box17503_14_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1071_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1071_left : Option (Grid 11) := box17503_14_gram1071_leftRows.map Grid.ofRows
private theorem box17503_14_gram1071_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1071_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1071_left := by decide +kernel

private def box17503_14_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1071_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1071_right : Option (Grid 11) := box17503_14_gram1071_rightRows.map Grid.ofRows
private theorem box17503_14_gram1071_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1071_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1071_right := by decide +kernel

private def box17503_14_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1071_left.bind (run row17503Orientation.signs 8 0x5198954354a14381408153a851a8519895a384a1a381938186718031))).map Grid.toRows)
private def box17503_14_gram1072_run0 : Option (Grid 11) := box17503_14_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1072_run0_eq : (box17503_14_gram1071_left.bind (run row17503Orientation.signs 8 0x5198954354a14381408153a851a8519895a384a1a381938186718031)) = box17503_14_gram1072_run0 := by decide +kernel

private def box17503_14_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1072_run0.bind (run row17503Orientation.signs 6 0x5198954354a14381408153a8))).map Grid.toRows)
private def box17503_14_gram1072_run8 : Option (Grid 11) := box17503_14_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1072_run8_eq : (box17503_14_gram1072_run0.bind (run row17503Orientation.signs 6 0x5198954354a14381408153a8)) = box17503_14_gram1072_run8 := by decide +kernel

private theorem box17503_14_gram1072_run : box17503_14_gram1071_left.bind (run row17503Orientation.signs 14 0x5198954354a14381408153a851a8519895a384a1a381938186718031) = box17503_14_gram1072_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5198954354a14381408153a851a8519895a384a1a381938186718031 box17503_14_gram1072_run0_eq (box17503_14_gram1072_run8_eq)

private def box17503_14_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1072_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1072_left : Option (Grid 11) := box17503_14_gram1072_leftRows.map Grid.ofRows
private theorem box17503_14_gram1072_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1072_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1072_left := by decide +kernel

private def box17503_14_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1072_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1072_right : Option (Grid 11) := box17503_14_gram1072_rightRows.map Grid.ofRows
private theorem box17503_14_gram1072_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1072_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1072_right := by decide +kernel

private def box17503_14_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1072_left.bind (run row17503Orientation.signs 8 0x321032a992762176a28561946152725182a021a06480a285605275a182a051a850a897a1a081a941a041))).map Grid.toRows)
private def box17503_14_gram1073_run0 : Option (Grid 11) := box17503_14_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1073_run0_eq : (box17503_14_gram1072_left.bind (run row17503Orientation.signs 8 0x321032a992762176a28561946152725182a021a06480a285605275a182a051a850a897a1a081a941a041)) = box17503_14_gram1073_run0 := by decide +kernel

private def box17503_14_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1073_run0.bind (run row17503Orientation.signs 8 0x321032a992762176a28561946152725182a021a06480a2856052))).map Grid.toRows)
private def box17503_14_gram1073_run8 : Option (Grid 11) := box17503_14_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1073_run8_eq : (box17503_14_gram1073_run0.bind (run row17503Orientation.signs 8 0x321032a992762176a28561946152725182a021a06480a2856052)) = box17503_14_gram1073_run8 := by decide +kernel

private def box17503_14_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1073_run8.bind (run row17503Orientation.signs 5 0x321032a992762176a285))).map Grid.toRows)
private def box17503_14_gram1073_run16 : Option (Grid 11) := box17503_14_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1073_run16_eq : (box17503_14_gram1073_run8.bind (run row17503Orientation.signs 5 0x321032a992762176a285)) = box17503_14_gram1073_run16 := by decide +kernel

private theorem box17503_14_gram1073_run : box17503_14_gram1072_left.bind (run row17503Orientation.signs 21 0x321032a992762176a28561946152725182a021a06480a285605275a182a051a850a897a1a081a941a041) = box17503_14_gram1073_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a992762176a28561946152725182a021a06480a285605275a182a051a850a897a1a081a941a041 box17503_14_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a992762176a28561946152725182a021a06480a2856052 box17503_14_gram1073_run8_eq (box17503_14_gram1073_run16_eq))

def box17503_14_gram1073 : Tree 11 := .close 21 0x321032a992762176a28561946152725182a021a06480a285605275a182a051a850a897a1a081a941a041
private theorem box17503_14_gram1073_checked : box17503_14_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1072_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1073_run (by decide +kernel)

private def box17503_14_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1072_right.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183954387a184a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1074_run0 : Option (Grid 11) := box17503_14_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1074_run0_eq : (box17503_14_gram1072_right.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183954387a184a154a140a1a381a081a941)) = box17503_14_gram1074_run0 := by decide +kernel

private def box17503_14_gram1074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1074_run0.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183))).map Grid.toRows)
private def box17503_14_gram1074_run8 : Option (Grid 11) := box17503_14_gram1074_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1074_run8_eq : (box17503_14_gram1074_run0.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183)) = box17503_14_gram1074_run8 := by decide +kernel

private def box17503_14_gram1074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1074_run8.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a9417031))).map Grid.toRows)
private def box17503_14_gram1074_run16 : Option (Grid 11) := box17503_14_gram1074_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1074_run16_eq : (box17503_14_gram1074_run8.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a9417031)) = box17503_14_gram1074_run16 := by decide +kernel

private def box17503_14_gram1074_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1074_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a9519861945043))).map Grid.toRows)
private def box17503_14_gram1074_run24 : Option (Grid 11) := box17503_14_gram1074_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1074_run24_eq : (box17503_14_gram1074_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a9519861945043)) = box17503_14_gram1074_run24 := by decide +kernel

private def box17503_14_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1074_run24.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a1))).map Grid.toRows)
private def box17503_14_gram1074_run32 : Option (Grid 11) := box17503_14_gram1074_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1074_run32_eq : (box17503_14_gram1074_run24.bind (run row17503Orientation.signs 8 0x8064605265718690648061209076619460845043605275a154a1)) = box17503_14_gram1074_run32 := by decide +kernel

private def box17503_14_gram1074_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1074_run32.bind (run row17503Orientation.signs 5 0x80646052657186906480))).map Grid.toRows)
private def box17503_14_gram1074_run40 : Option (Grid 11) := box17503_14_gram1074_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1074_run40_eq : (box17503_14_gram1074_run32.bind (run row17503Orientation.signs 5 0x80646052657186906480)) = box17503_14_gram1074_run40 := by decide +kernel

private theorem box17503_14_gram1074_run : box17503_14_gram1072_right.bind (run row17503Orientation.signs 45 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183954387a184a154a140a1a381a081a941) = box17503_14_gram1074_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183954387a184a154a140a1a381a081a941 box17503_14_gram1074_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183 box17503_14_gram1074_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a9417031 box17503_14_gram1074_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a9519861945043 box17503_14_gram1074_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8064605265718690648061209076619460845043605275a154a1 box17503_14_gram1074_run32_eq (box17503_14_gram1074_run40_eq)))))

def box17503_14_gram1074 : Tree 11 := .close 45 0x8064605265718690648061209076619460845043605275a154a186716571215064a961a951986194504397a175a154a1438190814081a941703164a995a853a891a851a8519891a47183954387a184a154a140a1a381a081a941
private theorem box17503_14_gram1074_checked : box17503_14_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1072_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1074_run (by decide +kernel)

def box17503_14_gram1072 : Tree 11 := .split 14 0x5198954354a14381408153a851a8519895a384a1a381938186718031 1 10 (132860030457040) box17503_14_gram1073 box17503_14_gram1074
private theorem box17503_14_gram1072_checked : box17503_14_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1071_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1072_run box17503_14_gram1072_left_eq box17503_14_gram1072_right_eq box17503_14_gram1073_checked box17503_14_gram1074_checked

private def box17503_14_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1071_right.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a184a140a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1075_run0 : Option (Grid 11) := box17503_14_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1075_run0_eq : (box17503_14_gram1071_right.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a184a140a1a981a3819381a08190818031)) = box17503_14_gram1075_run0 := by decide +kernel

private def box17503_14_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1075_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a1))).map Grid.toRows)
private def box17503_14_gram1075_run8 : Option (Grid 11) := box17503_14_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1075_run8_eq : (box17503_14_gram1075_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a1)) = box17503_14_gram1075_run8 := by decide +kernel

private def box17503_14_gram1075_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1075_run8.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a8))).map Grid.toRows)
private def box17503_14_gram1075_run16 : Option (Grid 11) := box17503_14_gram1075_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1075_run16_eq : (box17503_14_gram1075_run8.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a8)) = box17503_14_gram1075_run16 := by decide +kernel

private def box17503_14_gram1075_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1075_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a9))).map Grid.toRows)
private def box17503_14_gram1075_run24 : Option (Grid 11) := box17503_14_gram1075_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1075_run24_eq : (box17503_14_gram1075_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a9)) = box17503_14_gram1075_run24 := by decide +kernel

private def box17503_14_gram1075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1075_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194))).map Grid.toRows)
private def box17503_14_gram1075_run32 : Option (Grid 11) := box17503_14_gram1075_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1075_run32_eq : (box17503_14_gram1075_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648051986194)) = box17503_14_gram1075_run32 := by decide +kernel

private def box17503_14_gram1075_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1075_run32.bind (run row17503Orientation.signs 4 0x8630861063106194))).map Grid.toRows)
private def box17503_14_gram1075_run40 : Option (Grid 11) := box17503_14_gram1075_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1075_run40_eq : (box17503_14_gram1075_run32.bind (run row17503Orientation.signs 4 0x8630861063106194)) = box17503_14_gram1075_run40 := by decide +kernel

private theorem box17503_14_gram1075_run : box17503_14_gram1071_right.bind (run row17503Orientation.signs 44 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a184a140a1a981a3819381a08190818031) = box17503_14_gram1075_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a184a140a1a981a3819381a08190818031 box17503_14_gram1075_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a1 box17503_14_gram1075_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a8 box17503_14_gram1075_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a9 box17503_14_gram1075_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x863086106310619460846152605286716571648051986194 box17503_14_gram1075_run32_eq (box17503_14_gram1075_run40_eq)))))

def box17503_14_gram1075 : Tree 11 := .close 44 0x863086106310619460846152605286716571648051986194605275a1408186716571849064a961a995a85198619475a1a94164a995a891a851a850a85198a09895a37183504387a184a140a1a981a3819381a08190818031
private theorem box17503_14_gram1075_checked : box17503_14_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1071_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1075_run (by decide +kernel)

def box17503_14_gram1071 : Tree 11 := .split 4 0x619464a9a94153a8 1 8 (140773561118213) box17503_14_gram1072 box17503_14_gram1075
private theorem box17503_14_gram1071_checked : box17503_14_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1069_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1071_run box17503_14_gram1071_left_eq box17503_14_gram1071_right_eq box17503_14_gram1072_checked box17503_14_gram1075_checked

def box17503_14_gram1069 : Tree 11 := .split 6 0x54a1438153a851a884a1a371 8 10 (-139024183135517) box17503_14_gram1070 box17503_14_gram1071
private theorem box17503_14_gram1069_checked : box17503_14_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1068_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1069_run box17503_14_gram1069_left_eq box17503_14_gram1069_right_eq box17503_14_gram1070_checked box17503_14_gram1071_checked

private def box17503_14_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1068_right.bind (run row17503Orientation.signs 8 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a891a4718387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_14_gram1076_run0 : Option (Grid 11) := box17503_14_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1076_run0_eq : (box17503_14_gram1068_right.bind (run row17503Orientation.signs 8 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a891a4718387a184a140a1a081a371a031)) = box17503_14_gram1076_run0 := by decide +kernel

private def box17503_14_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1076_run0.bind (run row17503Orientation.signs 8 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a8))).map Grid.toRows)
private def box17503_14_gram1076_run8 : Option (Grid 11) := box17503_14_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1076_run8_eq : (box17503_14_gram1076_run0.bind (run row17503Orientation.signs 8 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a8)) = box17503_14_gram1076_run8 := by decide +kernel

private def box17503_14_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1076_run8.bind (run row17503Orientation.signs 8 0x504354a186715198619464a961a995a3))).map Grid.toRows)
private def box17503_14_gram1076_run16 : Option (Grid 11) := box17503_14_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1076_run16_eq : (box17503_14_gram1076_run8.bind (run row17503Orientation.signs 8 0x504354a186715198619464a961a995a3)) = box17503_14_gram1076_run16 := by decide +kernel

private theorem box17503_14_gram1076_run : box17503_14_gram1068_right.bind (run row17503Orientation.signs 24 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a891a4718387a184a140a1a081a371a031) = box17503_14_gram1076_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a891a4718387a184a140a1a081a371a031 box17503_14_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a8 box17503_14_gram1076_run8_eq (box17503_14_gram1076_run16_eq))

private def box17503_14_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1076_run16 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1076_left : Option (Grid 11) := box17503_14_gram1076_leftRows.map Grid.ofRows
private theorem box17503_14_gram1076_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1076_run16 0 0 8 10 (-139024183135517) false = box17503_14_gram1076_left := by decide +kernel

private def box17503_14_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1076_run16 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1076_right : Option (Grid 11) := box17503_14_gram1076_rightRows.map Grid.ofRows
private theorem box17503_14_gram1076_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1076_run16 0 0 8 10 (-139024183135517) true = box17503_14_gram1076_right := by decide +kernel

private def box17503_14_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1076_left.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571903121a061a975a893a891a851a850a8a098a28587a1a981a081))).map Grid.toRows)
private def box17503_14_gram1077_run0 : Option (Grid 11) := box17503_14_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1077_run0_eq : (box17503_14_gram1076_left.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571903121a061a975a893a891a851a850a8a098a28587a1a981a081)) = box17503_14_gram1077_run0 := by decide +kernel

private def box17503_14_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1077_run0.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571903121a061a975a893a8))).map Grid.toRows)
private def box17503_14_gram1077_run8 : Option (Grid 11) := box17503_14_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1077_run8_eq : (box17503_14_gram1077_run0.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571903121a061a975a893a8)) = box17503_14_gram1077_run8 := by decide +kernel

private def box17503_14_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1077_run8.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_14_gram1077_run16 : Option (Grid 11) := box17503_14_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1077_run16_eq : (box17503_14_gram1077_run8.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_14_gram1077_run16 := by decide +kernel

private theorem box17503_14_gram1077_run : box17503_14_gram1076_left.bind (run row17503Orientation.signs 19 0x9062605292a1608186716571903121a061a975a893a891a851a850a8a098a28587a1a981a081) = box17503_14_gram1077_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9062605292a1608186716571903121a061a975a893a891a851a850a8a098a28587a1a981a081 box17503_14_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a1608186716571903121a061a975a893a8 box17503_14_gram1077_run8_eq (box17503_14_gram1077_run16_eq))

def box17503_14_gram1077 : Tree 11 := .close 19 0x9062605292a1608186716571903121a061a975a893a891a851a850a8a098a28587a1a981a081
private theorem box17503_14_gram1077_checked : box17503_14_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1076_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1077_run (by decide +kernel)

private def box17503_14_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1076_right.bind (run row17503Orientation.signs 8 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571648051986052657195a875a851a850a8))).map Grid.toRows)
private def box17503_14_gram1078_run0 : Option (Grid 11) := box17503_14_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1078_run0_eq : (box17503_14_gram1076_right.bind (run row17503Orientation.signs 8 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571648051986052657195a875a851a850a8)) = box17503_14_gram1078_run0 := by decide +kernel

private def box17503_14_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1078_run0.bind (run row17503Orientation.signs 8 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571))).map Grid.toRows)
private def box17503_14_gram1078_run8 : Option (Grid 11) := box17503_14_gram1078_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1078_run8_eq : (box17503_14_gram1078_run0.bind (run row17503Orientation.signs 8 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571)) = box17503_14_gram1078_run8 := by decide +kernel

private def box17503_14_gram1078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1078_run8.bind (run row17503Orientation.signs 8 0xa08550626081657186906130631050986084906260528671657163716380))).map Grid.toRows)
private def box17503_14_gram1078_run16 : Option (Grid 11) := box17503_14_gram1078_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1078_run16_eq : (box17503_14_gram1078_run8.bind (run row17503Orientation.signs 8 0xa08550626081657186906130631050986084906260528671657163716380)) = box17503_14_gram1078_run16 := by decide +kernel

private def box17503_14_gram1078_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1078_run16.bind (run row17503Orientation.signs 7 0xa085506260816571869061306310))).map Grid.toRows)
private def box17503_14_gram1078_run24 : Option (Grid 11) := box17503_14_gram1078_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1078_run24_eq : (box17503_14_gram1078_run16.bind (run row17503Orientation.signs 7 0xa085506260816571869061306310)) = box17503_14_gram1078_run24 := by decide +kernel

private theorem box17503_14_gram1078_run : box17503_14_gram1076_right.bind (run row17503Orientation.signs 31 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571648051986052657195a875a851a850a8) = box17503_14_gram1078_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571648051986052657195a875a851a850a8 box17503_14_gram1078_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571 box17503_14_gram1078_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa08550626081657186906130631050986084906260528671657163716380 box17503_14_gram1078_run16_eq (box17503_14_gram1078_run24_eq)))

def box17503_14_gram1078 : Tree 11 := .close 31 0xa0855062608165718690613063105098608490626052867165716371638061946084605265716480619460526571648051986052657195a875a851a850a8
private theorem box17503_14_gram1078_checked : box17503_14_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1076_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1078_run (by decide +kernel)

def box17503_14_gram1076 : Tree 11 := .split 24 0x504354a186715198619464a961a995a392a18491938143819081a94153a891a891a4718387a184a140a1a081a371a031 8 10 (-139024183135517) box17503_14_gram1077 box17503_14_gram1078
private theorem box17503_14_gram1076_checked : box17503_14_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1068_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1076_run box17503_14_gram1076_left_eq box17503_14_gram1076_right_eq box17503_14_gram1077_checked box17503_14_gram1078_checked

def box17503_14_gram1068 : Tree 11 := .split 7 0x9081903191a8718387a193818031 1 10 (139024183135517) box17503_14_gram1069 box17503_14_gram1076
private theorem box17503_14_gram1068_checked : box17503_14_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1048_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1068_run box17503_14_gram1068_left_eq box17503_14_gram1068_right_eq box17503_14_gram1069_checked box17503_14_gram1076_checked

def box17503_14_gram1048 : Tree 11 := .split 3 0x91a882a5a285 1 8 (128795131357800) box17503_14_gram1049 box17503_14_gram1068
theorem box17503_14_gram1048_checked : box17503_14_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1047_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1048_run box17503_14_gram1048_left_eq box17503_14_gram1048_right_eq box17503_14_gram1049_checked box17503_14_gram1068_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
