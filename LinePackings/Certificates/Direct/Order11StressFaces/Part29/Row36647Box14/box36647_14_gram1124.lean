module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1094_right.bind (run row36647Orientation.signs 1 0x9864))).map Grid.toRows)
private def box36647_14_gram1124_run0 : Option (Grid 11) := box36647_14_gram1124_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1124_run0_eq : (box36647_14_gram1094_right.bind (run row36647Orientation.signs 1 0x9864)) = box36647_14_gram1124_run0 := by decide +kernel

private theorem box36647_14_gram1124_run : box36647_14_gram1094_right.bind (run row36647Orientation.signs 1 0x9864) = box36647_14_gram1124_run0 :=
  box36647_14_gram1124_run0_eq

private def box36647_14_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1124_run0 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1124_left : Option (Grid 11) := box36647_14_gram1124_leftRows.map Grid.ofRows
private theorem box36647_14_gram1124_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1124_run0 0 0 5 6 (151352488492470) false = box36647_14_gram1124_left := by decide +kernel

private def box36647_14_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1124_run0 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1124_right : Option (Grid 11) := box36647_14_gram1124_rightRows.map Grid.ofRows
private theorem box36647_14_gram1124_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1124_run0 0 0 5 6 (151352488492470) true = box36647_14_gram1124_right := by decide +kernel

private def box36647_14_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1124_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram1125_run0 : Option (Grid 11) := box36647_14_gram1125_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1125_run0_eq : (box36647_14_gram1124_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1125_run0 := by decide +kernel

private theorem box36647_14_gram1125_run : box36647_14_gram1124_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1125_run0 :=
  box36647_14_gram1125_run0_eq

private def box36647_14_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1125_run0 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1125_left : Option (Grid 11) := box36647_14_gram1125_leftRows.map Grid.ofRows
private theorem box36647_14_gram1125_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1125_run0 0 0 4 5 (126695877778564) false = box36647_14_gram1125_left := by decide +kernel

private def box36647_14_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1125_run0 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1125_right : Option (Grid 11) := box36647_14_gram1125_rightRows.map Grid.ofRows
private theorem box36647_14_gram1125_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1125_run0 0 0 4 5 (126695877778564) true = box36647_14_gram1125_right := by decide +kernel

private theorem box36647_14_gram1126_run : box36647_14_gram1125_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1125_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1125_left

private def box36647_14_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1125_left 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1126_left : Option (Grid 11) := box36647_14_gram1126_leftRows.map Grid.ofRows
private theorem box36647_14_gram1126_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1125_left 0 0 4 6 (-126695877778564) false = box36647_14_gram1126_left := by decide +kernel

private def box36647_14_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1125_left 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1126_right : Option (Grid 11) := box36647_14_gram1126_rightRows.map Grid.ofRows
private theorem box36647_14_gram1126_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1125_left 0 0 4 6 (-126695877778564) true = box36647_14_gram1126_right := by decide +kernel

private def box36647_14_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1126_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_14_gram1127_run0 : Option (Grid 11) := box36647_14_gram1127_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1127_run0_eq : (box36647_14_gram1126_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_14_gram1127_run0 := by decide +kernel

private theorem box36647_14_gram1127_run : box36647_14_gram1126_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_14_gram1127_run0 :=
  box36647_14_gram1127_run0_eq

private def box36647_14_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1127_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1127_left : Option (Grid 11) := box36647_14_gram1127_leftRows.map Grid.ofRows
private theorem box36647_14_gram1127_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1127_run0 0 0 5 6 (126695877778564) false = box36647_14_gram1127_left := by decide +kernel

private def box36647_14_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1127_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1127_right : Option (Grid 11) := box36647_14_gram1127_rightRows.map Grid.ofRows
private theorem box36647_14_gram1127_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1127_run0 0 0 5 6 (126695877778564) true = box36647_14_gram1127_right := by decide +kernel

private def box36647_14_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1127_left.bind (run row36647Orientation.signs 8 0xa654a462546264526542425121a9a964a452425121a942a6a465a265))).map Grid.toRows)
private def box36647_14_gram1128_run0 : Option (Grid 11) := box36647_14_gram1128_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1128_run0_eq : (box36647_14_gram1127_left.bind (run row36647Orientation.signs 8 0xa654a462546264526542425121a9a964a452425121a942a6a465a265)) = box36647_14_gram1128_run0 := by decide +kernel

private def box36647_14_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1128_run0.bind (run row36647Orientation.signs 6 0xa654a4625462645265424251))).map Grid.toRows)
private def box36647_14_gram1128_run8 : Option (Grid 11) := box36647_14_gram1128_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1128_run8_eq : (box36647_14_gram1128_run0.bind (run row36647Orientation.signs 6 0xa654a4625462645265424251)) = box36647_14_gram1128_run8 := by decide +kernel

private theorem box36647_14_gram1128_run : box36647_14_gram1127_left.bind (run row36647Orientation.signs 14 0xa654a462546264526542425121a9a964a452425121a942a6a465a265) = box36647_14_gram1128_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa654a462546264526542425121a9a964a452425121a942a6a465a265 box36647_14_gram1128_run0_eq (box36647_14_gram1128_run8_eq)

def box36647_14_gram1128 : Tree 11 := .close 14 0xa654a462546264526542425121a9a964a452425121a942a6a465a265
private theorem box36647_14_gram1128_checked : box36647_14_gram1128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1127_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1128_run (by decide +kernel)

private def box36647_14_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1127_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652))).map Grid.toRows)
private def box36647_14_gram1129_run0 : Option (Grid 11) := box36647_14_gram1129_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1129_run0_eq : (box36647_14_gram1127_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652)) = box36647_14_gram1129_run0 := by decide +kernel

private def box36647_14_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1129_run0.bind (run row36647Orientation.signs 8 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a4526152))).map Grid.toRows)
private def box36647_14_gram1129_run8 : Option (Grid 11) := box36647_14_gram1129_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1129_run8_eq : (box36647_14_gram1129_run0.bind (run row36647Orientation.signs 8 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a4526152)) = box36647_14_gram1129_run8 := by decide +kernel

private def box36647_14_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1129_run8.bind (run row36647Orientation.signs 8 0x425121a9429692a4a492a46292a1a961))).map Grid.toRows)
private def box36647_14_gram1129_run16 : Option (Grid 11) := box36647_14_gram1129_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1129_run16_eq : (box36647_14_gram1129_run8.bind (run row36647Orientation.signs 8 0x425121a9429692a4a492a46292a1a961)) = box36647_14_gram1129_run16 := by decide +kernel

private theorem box36647_14_gram1129_run : box36647_14_gram1127_right.bind (run row36647Orientation.signs 24 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652) = box36647_14_gram1129_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652 box36647_14_gram1129_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a4526152 box36647_14_gram1129_run8_eq (box36647_14_gram1129_run16_eq))

def box36647_14_gram1129 : Tree 11 := .close 24 0x425121a9429692a4a492a46292a1a961425121a942966194a9649154a452615292a1425121a942a69276a26595647652
private theorem box36647_14_gram1129_checked : box36647_14_gram1129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1127_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1129_run (by decide +kernel)

def box36647_14_gram1127 : Tree 11 := .split 3 0x9154a9649564 5 6 (126695877778564) box36647_14_gram1128 box36647_14_gram1129
private theorem box36647_14_gram1127_checked : box36647_14_gram1127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1126_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1127_run box36647_14_gram1127_left_eq box36647_14_gram1127_right_eq box36647_14_gram1128_checked box36647_14_gram1129_checked

private def box36647_14_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1126_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564))).map Grid.toRows)
private def box36647_14_gram1130_run0 : Option (Grid 11) := box36647_14_gram1130_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1130_run0_eq : (box36647_14_gram1126_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564)) = box36647_14_gram1130_run0 := by decide +kernel

private theorem box36647_14_gram1130_run : box36647_14_gram1126_right.bind (run row36647Orientation.signs 5 0x6194915442a6a9649564) = box36647_14_gram1130_run0 :=
  box36647_14_gram1130_run0_eq

private def box36647_14_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1130_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1130_left : Option (Grid 11) := box36647_14_gram1130_leftRows.map Grid.ofRows
private theorem box36647_14_gram1130_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1130_run0 0 0 5 6 (126695877778564) false = box36647_14_gram1130_left := by decide +kernel

private def box36647_14_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1130_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1130_right : Option (Grid 11) := box36647_14_gram1130_rightRows.map Grid.ofRows
private theorem box36647_14_gram1130_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1130_run0 0 0 5 6 (126695877778564) true = box36647_14_gram1130_right := by decide +kernel

private def box36647_14_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1130_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_14_gram1131_run0 : Option (Grid 11) := box36647_14_gram1131_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1131_run0_eq : (box36647_14_gram1130_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_14_gram1131_run0 := by decide +kernel

private theorem box36647_14_gram1131_run : box36647_14_gram1130_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_14_gram1131_run0 :=
  box36647_14_gram1131_run0_eq

def box36647_14_gram1131 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_14_gram1131_checked : box36647_14_gram1131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1130_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1131_run (by decide +kernel)

private def box36647_14_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1130_right.bind (run row36647Orientation.signs 8 0x5264546264526542425121a942a6a465a265))).map Grid.toRows)
private def box36647_14_gram1132_run0 : Option (Grid 11) := box36647_14_gram1132_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1132_run0_eq : (box36647_14_gram1130_right.bind (run row36647Orientation.signs 8 0x5264546264526542425121a942a6a465a265)) = box36647_14_gram1132_run0 := by decide +kernel

private def box36647_14_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1132_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_14_gram1132_run8 : Option (Grid 11) := box36647_14_gram1132_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1132_run8_eq : (box36647_14_gram1132_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_14_gram1132_run8 := by decide +kernel

private theorem box36647_14_gram1132_run : box36647_14_gram1130_right.bind (run row36647Orientation.signs 9 0x5264546264526542425121a942a6a465a265) = box36647_14_gram1132_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x5264546264526542425121a942a6a465a265 box36647_14_gram1132_run0_eq (box36647_14_gram1132_run8_eq)

def box36647_14_gram1132 : Tree 11 := .close 9 0x5264546264526542425121a942a6a465a265
private theorem box36647_14_gram1132_checked : box36647_14_gram1132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1130_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1132_run (by decide +kernel)

def box36647_14_gram1130 : Tree 11 := .split 5 0x6194915442a6a9649564 5 6 (126695877778564) box36647_14_gram1131 box36647_14_gram1132
private theorem box36647_14_gram1130_checked : box36647_14_gram1130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1126_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1130_run box36647_14_gram1130_left_eq box36647_14_gram1130_right_eq box36647_14_gram1131_checked box36647_14_gram1132_checked

def box36647_14_gram1126 : Tree 11 := .split 0 0x0 4 6 (-126695877778564) box36647_14_gram1127 box36647_14_gram1130
private theorem box36647_14_gram1126_checked : box36647_14_gram1126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1125_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1126_run box36647_14_gram1126_left_eq box36647_14_gram1126_right_eq box36647_14_gram1127_checked box36647_14_gram1130_checked

private def box36647_14_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1125_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_14_gram1133_run0 : Option (Grid 11) := box36647_14_gram1133_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1133_run0_eq : (box36647_14_gram1125_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_14_gram1133_run0 := by decide +kernel

private theorem box36647_14_gram1133_run : box36647_14_gram1125_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_14_gram1133_run0 :=
  box36647_14_gram1133_run0_eq

private def box36647_14_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1133_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1133_left : Option (Grid 11) := box36647_14_gram1133_leftRows.map Grid.ofRows
private theorem box36647_14_gram1133_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1133_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram1133_left := by decide +kernel

private def box36647_14_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1133_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1133_right : Option (Grid 11) := box36647_14_gram1133_rightRows.map Grid.ofRows
private theorem box36647_14_gram1133_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1133_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram1133_right := by decide +kernel

private def box36647_14_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1133_left.bind (run row36647Orientation.signs 8 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961615221a961949154a964986495648654))).map Grid.toRows)
private def box36647_14_gram1134_run0 : Option (Grid 11) := box36647_14_gram1134_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1134_run0_eq : (box36647_14_gram1133_left.bind (run row36647Orientation.signs 8 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961615221a961949154a964986495648654)) = box36647_14_gram1134_run0 := by decide +kernel

private def box36647_14_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1134_run0.bind (run row36647Orientation.signs 8 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961))).map Grid.toRows)
private def box36647_14_gram1134_run8 : Option (Grid 11) := box36647_14_gram1134_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1134_run8_eq : (box36647_14_gram1134_run0.bind (run row36647Orientation.signs 8 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961)) = box36647_14_gram1134_run8 := by decide +kernel

private def box36647_14_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1134_run8.bind (run row36647Orientation.signs 8 0x21a96184916481a961849164a96181a9618491646152a96181a9))).map Grid.toRows)
private def box36647_14_gram1134_run16 : Option (Grid 11) := box36647_14_gram1134_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1134_run16_eq : (box36647_14_gram1134_run8.bind (run row36647Orientation.signs 8 0x21a96184916481a961849164a96181a9618491646152a96181a9)) = box36647_14_gram1134_run16 := by decide +kernel

private def box36647_14_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1134_run16.bind (run row36647Orientation.signs 5 0x21a96184916481a96184))).map Grid.toRows)
private def box36647_14_gram1134_run24 : Option (Grid 11) := box36647_14_gram1134_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1134_run24_eq : (box36647_14_gram1134_run16.bind (run row36647Orientation.signs 5 0x21a96184916481a96184)) = box36647_14_gram1134_run24 := by decide +kernel

private theorem box36647_14_gram1134_run : box36647_14_gram1133_left.bind (run row36647Orientation.signs 29 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961615221a961949154a964986495648654) = box36647_14_gram1134_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961615221a961949154a964986495648654 box36647_14_gram1134_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961 box36647_14_gram1134_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x21a96184916481a961849164a96181a9618491646152a96181a9 box36647_14_gram1134_run16_eq (box36647_14_gram1134_run24_eq)))

private def box36647_14_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1134_run24 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1134_left : Option (Grid 11) := box36647_14_gram1134_leftRows.map Grid.ofRows
private theorem box36647_14_gram1134_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1134_run24 0 0 5 6 (126695877778564) false = box36647_14_gram1134_left := by decide +kernel

private def box36647_14_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1134_run24 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1134_right : Option (Grid 11) := box36647_14_gram1134_rightRows.map Grid.ofRows
private theorem box36647_14_gram1134_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1134_run24 0 0 5 6 (126695877778564) true = box36647_14_gram1134_right := by decide +kernel

private def box36647_14_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1134_left.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942969276a2659164615292a1a9617651))).map Grid.toRows)
private def box36647_14_gram1135_run0 : Option (Grid 11) := box36647_14_gram1135_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1135_run0_eq : (box36647_14_gram1134_left.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942969276a2659164615292a1a9617651)) = box36647_14_gram1135_run0 := by decide +kernel

private def box36647_14_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1135_run0.bind (run row36647Orientation.signs 6 0x4296926492a1a961425121a9))).map Grid.toRows)
private def box36647_14_gram1135_run8 : Option (Grid 11) := box36647_14_gram1135_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1135_run8_eq : (box36647_14_gram1135_run0.bind (run row36647Orientation.signs 6 0x4296926492a1a961425121a9)) = box36647_14_gram1135_run8 := by decide +kernel

private theorem box36647_14_gram1135_run : box36647_14_gram1134_left.bind (run row36647Orientation.signs 14 0x4296926492a1a961425121a942969276a2659164615292a1a9617651) = box36647_14_gram1135_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x4296926492a1a961425121a942969276a2659164615292a1a9617651 box36647_14_gram1135_run0_eq (box36647_14_gram1135_run8_eq)

def box36647_14_gram1135 : Tree 11 := .close 14 0x4296926492a1a961425121a942969276a2659164615292a1a9617651
private theorem box36647_14_gram1135_checked : box36647_14_gram1135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1134_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1135_run (by decide +kernel)

private def box36647_14_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1134_right.bind (run row36647Orientation.signs 8 0x429692769264769292a142514296a26592a1))).map Grid.toRows)
private def box36647_14_gram1136_run0 : Option (Grid 11) := box36647_14_gram1136_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1136_run0_eq : (box36647_14_gram1134_right.bind (run row36647Orientation.signs 8 0x429692769264769292a142514296a26592a1)) = box36647_14_gram1136_run0 := by decide +kernel

private def box36647_14_gram1136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1136_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_14_gram1136_run8 : Option (Grid 11) := box36647_14_gram1136_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1136_run8_eq : (box36647_14_gram1136_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_14_gram1136_run8 := by decide +kernel

private theorem box36647_14_gram1136_run : box36647_14_gram1134_right.bind (run row36647Orientation.signs 9 0x429692769264769292a142514296a26592a1) = box36647_14_gram1136_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x429692769264769292a142514296a26592a1 box36647_14_gram1136_run0_eq (box36647_14_gram1136_run8_eq)

def box36647_14_gram1136 : Tree 11 := .close 9 0x429692769264769292a142514296a26592a1
private theorem box36647_14_gram1136_checked : box36647_14_gram1136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1134_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1136_run (by decide +kernel)

def box36647_14_gram1134 : Tree 11 := .split 29 0x21a96184916481a961849164a96181a9618491646152a96181a921a991646152a96121a9618481a9a961615221a961949154a964986495648654 5 6 (126695877778564) box36647_14_gram1135 box36647_14_gram1136
private theorem box36647_14_gram1134_checked : box36647_14_gram1134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1133_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1134_run box36647_14_gram1134_left_eq box36647_14_gram1134_right_eq box36647_14_gram1135_checked box36647_14_gram1136_checked

private def box36647_14_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1133_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a991646152a96121a961949154615221a942a6a9649564))).map Grid.toRows)
private def box36647_14_gram1137_run0 : Option (Grid 11) := box36647_14_gram1137_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1137_run0_eq : (box36647_14_gram1133_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a991646152a96121a961949154615221a942a6a9649564)) = box36647_14_gram1137_run0 := by decide +kernel

private def box36647_14_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1137_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a991646152a961))).map Grid.toRows)
private def box36647_14_gram1137_run8 : Option (Grid 11) := box36647_14_gram1137_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1137_run8_eq : (box36647_14_gram1137_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a991646152a961)) = box36647_14_gram1137_run8 := by decide +kernel

private def box36647_14_gram1137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1137_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_14_gram1137_run16 : Option (Grid 11) := box36647_14_gram1137_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1137_run16_eq : (box36647_14_gram1137_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_14_gram1137_run16 := by decide +kernel

private theorem box36647_14_gram1137_run : box36647_14_gram1133_right.bind (run row36647Orientation.signs 17 0x429692a4a264a462425121a991646152a96121a961949154615221a942a6a9649564) = box36647_14_gram1137_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x429692a4a264a462425121a991646152a96121a961949154615221a942a6a9649564 box36647_14_gram1137_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x429692a4a264a462425121a991646152a961 box36647_14_gram1137_run8_eq (box36647_14_gram1137_run16_eq))

def box36647_14_gram1137 : Tree 11 := .close 17 0x429692a4a264a462425121a991646152a96121a961949154615221a942a6a9649564
private theorem box36647_14_gram1137_checked : box36647_14_gram1137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1133_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1137_run (by decide +kernel)

def box36647_14_gram1133 : Tree 11 := .split 2 0x9154a451 4 6 (-126695877778564) box36647_14_gram1134 box36647_14_gram1137
private theorem box36647_14_gram1133_checked : box36647_14_gram1133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1125_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1133_run box36647_14_gram1133_left_eq box36647_14_gram1133_right_eq box36647_14_gram1134_checked box36647_14_gram1137_checked

def box36647_14_gram1125 : Tree 11 := .split 1 0xa265 4 5 (126695877778564) box36647_14_gram1126 box36647_14_gram1133
private theorem box36647_14_gram1125_checked : box36647_14_gram1125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1124_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1125_run box36647_14_gram1125_left_eq box36647_14_gram1125_right_eq box36647_14_gram1126_checked box36647_14_gram1133_checked

private def box36647_14_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1124_right.bind (run row36647Orientation.signs 8 0x21505062605250626052506260525062605295a692767465a26550627652))).map Grid.toRows)
private def box36647_14_gram1138_run0 : Option (Grid 11) := box36647_14_gram1138_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1138_run0_eq : (box36647_14_gram1124_right.bind (run row36647Orientation.signs 8 0x21505062605250626052506260525062605295a692767465a26550627652)) = box36647_14_gram1138_run0 := by decide +kernel

private def box36647_14_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1138_run0.bind (run row36647Orientation.signs 7 0x2150506260525062605250626052))).map Grid.toRows)
private def box36647_14_gram1138_run8 : Option (Grid 11) := box36647_14_gram1138_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1138_run8_eq : (box36647_14_gram1138_run0.bind (run row36647Orientation.signs 7 0x2150506260525062605250626052)) = box36647_14_gram1138_run8 := by decide +kernel

private theorem box36647_14_gram1138_run : box36647_14_gram1124_right.bind (run row36647Orientation.signs 15 0x21505062605250626052506260525062605295a692767465a26550627652) = box36647_14_gram1138_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x21505062605250626052506260525062605295a692767465a26550627652 box36647_14_gram1138_run0_eq (box36647_14_gram1138_run8_eq)

private def box36647_14_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1138_run8 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1138_left : Option (Grid 11) := box36647_14_gram1138_leftRows.map Grid.ofRows
private theorem box36647_14_gram1138_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1138_run8 0 0 4 5 (126695877778564) false = box36647_14_gram1138_left := by decide +kernel

private def box36647_14_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1138_run8 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1138_right : Option (Grid 11) := box36647_14_gram1138_rightRows.map Grid.ofRows
private theorem box36647_14_gram1138_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1138_run8 0 0 4 5 (126695877778564) true = box36647_14_gram1138_right := by decide +kernel

private def box36647_14_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1138_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_14_gram1139_run0 : Option (Grid 11) := box36647_14_gram1139_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1139_run0_eq : (box36647_14_gram1138_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_14_gram1139_run0 := by decide +kernel

private theorem box36647_14_gram1139_run : box36647_14_gram1138_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_14_gram1139_run0 :=
  box36647_14_gram1139_run0_eq

private def box36647_14_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1139_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1139_left : Option (Grid 11) := box36647_14_gram1139_leftRows.map Grid.ofRows
private theorem box36647_14_gram1139_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1139_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram1139_left := by decide +kernel

private def box36647_14_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1139_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1139_right : Option (Grid 11) := box36647_14_gram1139_rightRows.map Grid.ofRows
private theorem box36647_14_gram1139_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1139_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram1139_right := by decide +kernel

private def box36647_14_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1139_left.bind (run row36647Orientation.signs 8 0x429692644251429692542154425121a94296a964a45292a1425121a94296915492a1a9649564))).map Grid.toRows)
private def box36647_14_gram1140_run0 : Option (Grid 11) := box36647_14_gram1140_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1140_run0_eq : (box36647_14_gram1139_left.bind (run row36647Orientation.signs 8 0x429692644251429692542154425121a94296a964a45292a1425121a94296915492a1a9649564)) = box36647_14_gram1140_run0 := by decide +kernel

private def box36647_14_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1140_run0.bind (run row36647Orientation.signs 8 0x429692644251429692542154425121a94296a964a452))).map Grid.toRows)
private def box36647_14_gram1140_run8 : Option (Grid 11) := box36647_14_gram1140_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1140_run8_eq : (box36647_14_gram1140_run0.bind (run row36647Orientation.signs 8 0x429692644251429692542154425121a94296a964a452)) = box36647_14_gram1140_run8 := by decide +kernel

private def box36647_14_gram1140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1140_run8.bind (run row36647Orientation.signs 3 0x429692644251))).map Grid.toRows)
private def box36647_14_gram1140_run16 : Option (Grid 11) := box36647_14_gram1140_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1140_run16_eq : (box36647_14_gram1140_run8.bind (run row36647Orientation.signs 3 0x429692644251)) = box36647_14_gram1140_run16 := by decide +kernel

private theorem box36647_14_gram1140_run : box36647_14_gram1139_left.bind (run row36647Orientation.signs 19 0x429692644251429692542154425121a94296a964a45292a1425121a94296915492a1a9649564) = box36647_14_gram1140_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x429692644251429692542154425121a94296a964a45292a1425121a94296915492a1a9649564 box36647_14_gram1140_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x429692644251429692542154425121a94296a964a452 box36647_14_gram1140_run8_eq (box36647_14_gram1140_run16_eq))

def box36647_14_gram1140 : Tree 11 := .close 19 0x429692644251429692542154425121a94296a964a45292a1425121a94296915492a1a9649564
private theorem box36647_14_gram1140_checked : box36647_14_gram1140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1139_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1140_run (by decide +kernel)

private def box36647_14_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1139_right.bind (run row36647Orientation.signs 8 0x7264425121a942767694a964a2647462a452425121a94296915492a1a9649564))).map Grid.toRows)
private def box36647_14_gram1141_run0 : Option (Grid 11) := box36647_14_gram1141_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1141_run0_eq : (box36647_14_gram1139_right.bind (run row36647Orientation.signs 8 0x7264425121a942767694a964a2647462a452425121a94296915492a1a9649564)) = box36647_14_gram1141_run0 := by decide +kernel

private def box36647_14_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1141_run0.bind (run row36647Orientation.signs 8 0x7264425121a942767694a964a2647462))).map Grid.toRows)
private def box36647_14_gram1141_run8 : Option (Grid 11) := box36647_14_gram1141_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1141_run8_eq : (box36647_14_gram1141_run0.bind (run row36647Orientation.signs 8 0x7264425121a942767694a964a2647462)) = box36647_14_gram1141_run8 := by decide +kernel

private theorem box36647_14_gram1141_run : box36647_14_gram1139_right.bind (run row36647Orientation.signs 16 0x7264425121a942767694a964a2647462a452425121a94296915492a1a9649564) = box36647_14_gram1141_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x7264425121a942767694a964a2647462a452425121a94296915492a1a9649564 box36647_14_gram1141_run0_eq (box36647_14_gram1141_run8_eq)

def box36647_14_gram1141 : Tree 11 := .close 16 0x7264425121a942767694a964a2647462a452425121a94296915492a1a9649564
private theorem box36647_14_gram1141_checked : box36647_14_gram1141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1139_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1141_run (by decide +kernel)

def box36647_14_gram1139 : Tree 11 := .split 1 0x9154 4 6 (-126695877778564) box36647_14_gram1140 box36647_14_gram1141
private theorem box36647_14_gram1139_checked : box36647_14_gram1139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1138_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1139_run box36647_14_gram1139_left_eq box36647_14_gram1139_right_eq box36647_14_gram1140_checked box36647_14_gram1141_checked

private def box36647_14_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1138_right.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a1425121a97465a9648654a2549154a4514251))).map Grid.toRows)
private def box36647_14_gram1142_run0 : Option (Grid 11) := box36647_14_gram1142_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run0_eq : (box36647_14_gram1138_right.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a1425121a97465a9648654a2549154a4514251)) = box36647_14_gram1142_run0 := by decide +kernel

private def box36647_14_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run0.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a14251))).map Grid.toRows)
private def box36647_14_gram1142_run8 : Option (Grid 11) := box36647_14_gram1142_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run8_eq : (box36647_14_gram1142_run0.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a14251)) = box36647_14_gram1142_run8 := by decide +kernel

private def box36647_14_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run8.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a9))).map Grid.toRows)
private def box36647_14_gram1142_run16 : Option (Grid 11) := box36647_14_gram1142_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run16_eq : (box36647_14_gram1142_run8.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a9)) = box36647_14_gram1142_run16 := by decide +kernel

private def box36647_14_gram1142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run16.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296))).map Grid.toRows)
private def box36647_14_gram1142_run24 : Option (Grid 11) := box36647_14_gram1142_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run24_eq : (box36647_14_gram1142_run16.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296)) = box36647_14_gram1142_run24 := by decide +kernel

private def box36647_14_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run24.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a2548254))).map Grid.toRows)
private def box36647_14_gram1142_run32 : Option (Grid 11) := box36647_14_gram1142_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run32_eq : (box36647_14_gram1142_run24.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a2548254)) = box36647_14_gram1142_run32 := by decide +kernel

private def box36647_14_gram1142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run32.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961))).map Grid.toRows)
private def box36647_14_gram1142_run40 : Option (Grid 11) := box36647_14_gram1142_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run40_eq : (box36647_14_gram1142_run32.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961)) = box36647_14_gram1142_run40 := by decide +kernel

private def box36647_14_gram1142_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run40.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a2548254))).map Grid.toRows)
private def box36647_14_gram1142_run48 : Option (Grid 11) := box36647_14_gram1142_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run48_eq : (box36647_14_gram1142_run40.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a2548254)) = box36647_14_gram1142_run48 := by decide +kernel

private def box36647_14_gram1142_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run48.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a961))).map Grid.toRows)
private def box36647_14_gram1142_run56 : Option (Grid 11) := box36647_14_gram1142_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run56_eq : (box36647_14_gram1142_run48.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a961)) = box36647_14_gram1142_run56 := by decide +kernel

private def box36647_14_gram1142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run56.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a2948254915421544372))).map Grid.toRows)
private def box36647_14_gram1142_run64 : Option (Grid 11) := box36647_14_gram1142_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run64_eq : (box36647_14_gram1142_run56.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a2948254915421544372)) = box36647_14_gram1142_run64 := by decide +kernel

private def box36647_14_gram1142_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run64.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a5))).map Grid.toRows)
private def box36647_14_gram1142_run72 : Option (Grid 11) := box36647_14_gram1142_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run72_eq : (box36647_14_gram1142_run64.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a5)) = box36647_14_gram1142_run72 := by decide +kernel

private def box36647_14_gram1142_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run72.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1))).map Grid.toRows)
private def box36647_14_gram1142_run80 : Option (Grid 11) := box36647_14_gram1142_run80Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run80_eq : (box36647_14_gram1142_run72.bind (run row36647Orientation.signs 8 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1)) = box36647_14_gram1142_run80 := by decide +kernel

private def box36647_14_gram1142_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1142_run80.bind (run row36647Orientation.signs 6 0x43204296927676a592a432a4))).map Grid.toRows)
private def box36647_14_gram1142_run88 : Option (Grid 11) := box36647_14_gram1142_run88Rows.map Grid.ofRows
private theorem box36647_14_gram1142_run88_eq : (box36647_14_gram1142_run80.bind (run row36647Orientation.signs 6 0x43204296927676a592a432a4)) = box36647_14_gram1142_run88 := by decide +kernel

private theorem box36647_14_gram1142_run : box36647_14_gram1138_right.bind (run row36647Orientation.signs 94 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a1425121a97465a9648654a2549154a4514251) = box36647_14_gram1142_run88 :=
  run_from_eq row36647Orientation.signs 8 86 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a1425121a97465a9648654a2549154a4514251 box36647_14_gram1142_run0_eq (run_from_eq row36647Orientation.signs 8 78 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a14251 box36647_14_gram1142_run8_eq (run_from_eq row36647Orientation.signs 8 70 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a9 box36647_14_gram1142_run16_eq (run_from_eq row36647Orientation.signs 8 62 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296 box36647_14_gram1142_run24_eq (run_from_eq row36647Orientation.signs 8 54 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a2548254 box36647_14_gram1142_run32_eq (run_from_eq row36647Orientation.signs 8 46 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961 box36647_14_gram1142_run40_eq (run_from_eq row36647Orientation.signs 8 38 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a2548254 box36647_14_gram1142_run48_eq (run_from_eq row36647Orientation.signs 8 30 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a961 box36647_14_gram1142_run56_eq (run_from_eq row36647Orientation.signs 8 22 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a2948254915421544372 box36647_14_gram1142_run64_eq (run_from_eq row36647Orientation.signs 8 14 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a5 box36647_14_gram1142_run72_eq (run_from_eq row36647Orientation.signs 8 6 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1 box36647_14_gram1142_run80_eq (box36647_14_gram1142_run88_eq)))))))))))

def box36647_14_gram1142 : Tree 11 := .close 94 0x43204296927676a592a432a4a264a4924382a452a942a742a34292a1a96142514051324082a64296927686a576a592a48594a29482549154215443729562a45261529842a742504292a1a9614251405121a9429682a5a964a254825491549562a45261528542504292a1a961425121a9429682a58594a964a254825491549562a452615292a1425121a94296a964a25491549562a45292a1425121a942966175a25491547154956292a1425121a97465a9648654a2549154a4514251
private theorem box36647_14_gram1142_checked : box36647_14_gram1142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1138_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1142_run (by decide +kernel)

def box36647_14_gram1138 : Tree 11 := .split 15 0x21505062605250626052506260525062605295a692767465a26550627652 4 5 (126695877778564) box36647_14_gram1139 box36647_14_gram1142
private theorem box36647_14_gram1138_checked : box36647_14_gram1138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1124_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1138_run box36647_14_gram1138_left_eq box36647_14_gram1138_right_eq box36647_14_gram1139_checked box36647_14_gram1142_checked

def box36647_14_gram1124 : Tree 11 := .split 1 0x9864 5 6 (151352488492470) box36647_14_gram1125 box36647_14_gram1138
theorem box36647_14_gram1124_checked : box36647_14_gram1124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1094_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1124_run box36647_14_gram1124_left_eq box36647_14_gram1124_right_eq box36647_14_gram1125_checked box36647_14_gram1138_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
