module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1122_left.bind (run row27686Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box27686_24_gram1123_run0 : Option (Grid 12) := box27686_24_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1123_run0_eq : (box27686_24_gram1122_left.bind (run row27686Orientation.signs 3 0x321021303210)) = box27686_24_gram1123_run0 := by decide +kernel

private theorem box27686_24_gram1123_run : box27686_24_gram1122_left.bind (run row27686Orientation.signs 3 0x321021303210) = box27686_24_gram1123_run0 :=
  box27686_24_gram1123_run0_eq

private def box27686_24_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1123_run0 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram1123_left : Option (Grid 12) := box27686_24_gram1123_leftRows.map Grid.ofRows
private theorem box27686_24_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1123_run0 0 0 1 10 (72042579107136) false = box27686_24_gram1123_left := by decide +kernel

private def box27686_24_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1123_run0 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram1123_right : Option (Grid 12) := box27686_24_gram1123_rightRows.map Grid.ofRows
private theorem box27686_24_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1123_run0 0 0 1 10 (72042579107136) true = box27686_24_gram1123_right := by decide +kernel

private theorem box27686_24_gram1124_run : box27686_24_gram1123_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1123_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1123_left

private def box27686_24_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1123_left 0 0 3 7 (90191445375991) false).map Grid.toRows)
private def box27686_24_gram1124_left : Option (Grid 12) := box27686_24_gram1124_leftRows.map Grid.ofRows
private theorem box27686_24_gram1124_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1123_left 0 0 3 7 (90191445375991) false = box27686_24_gram1124_left := by decide +kernel

private def box27686_24_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1123_left 0 0 3 7 (90191445375991) true).map Grid.toRows)
private def box27686_24_gram1124_right : Option (Grid 12) := box27686_24_gram1124_rightRows.map Grid.ofRows
private theorem box27686_24_gram1124_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1123_left 0 0 3 7 (90191445375991) true = box27686_24_gram1124_right := by decide +kernel

private theorem box27686_24_gram1125_run : box27686_24_gram1124_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1124_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1124_left

private def box27686_24_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1124_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram1125_left : Option (Grid 12) := box27686_24_gram1125_leftRows.map Grid.ofRows
private theorem box27686_24_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1124_left 0 0 1 7 (-94769787918477) false = box27686_24_gram1125_left := by decide +kernel

private def box27686_24_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1124_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram1125_right : Option (Grid 12) := box27686_24_gram1125_rightRows.map Grid.ofRows
private theorem box27686_24_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1124_left 0 0 1 7 (-94769787918477) true = box27686_24_gram1125_right := by decide +kernel

private def box27686_24_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1125_left.bind (run row27686Orientation.signs 18 0x32108273a271923121303210213032109230823021303210917321734371327187317031))).map Grid.toRows)
private def box27686_24_gram1126_run0 : Option (Grid 12) := box27686_24_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1126_run0_eq : (box27686_24_gram1125_left.bind (run row27686Orientation.signs 18 0x32108273a271923121303210213032109230823021303210917321734371327187317031)) = box27686_24_gram1126_run0 := by decide +kernel

private theorem box27686_24_gram1126_run : box27686_24_gram1125_left.bind (run row27686Orientation.signs 18 0x32108273a271923121303210213032109230823021303210917321734371327187317031) = box27686_24_gram1126_run0 :=
  box27686_24_gram1126_run0_eq

private def box27686_24_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1126_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram1126_left : Option (Grid 12) := box27686_24_gram1126_leftRows.map Grid.ofRows
private theorem box27686_24_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1126_run0 0 0 1 10 (49315370295797) false = box27686_24_gram1126_left := by decide +kernel

private def box27686_24_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1126_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram1126_right : Option (Grid 12) := box27686_24_gram1126_rightRows.map Grid.ofRows
private theorem box27686_24_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1126_run0 0 0 1 10 (49315370295797) true = box27686_24_gram1126_right := by decide +kernel

private def box27686_24_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1126_left.bind (run row27686Orientation.signs 17 0x87a1874184a08490983084a781a78493a083a07380739832873282a1a471a251a321))).map Grid.toRows)
private def box27686_24_gram1127_run0 : Option (Grid 12) := box27686_24_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1127_run0_eq : (box27686_24_gram1126_left.bind (run row27686Orientation.signs 17 0x87a1874184a08490983084a781a78493a083a07380739832873282a1a471a251a321)) = box27686_24_gram1127_run0 := by decide +kernel

private theorem box27686_24_gram1127_run : box27686_24_gram1126_left.bind (run row27686Orientation.signs 17 0x87a1874184a08490983084a781a78493a083a07380739832873282a1a471a251a321) = box27686_24_gram1127_run0 :=
  box27686_24_gram1127_run0_eq

def box27686_24_gram1127 : Tree 12 := .close 17 0x87a1874184a08490983084a781a78493a083a07380739832873282a1a471a251a321
private theorem box27686_24_gram1127_checked : box27686_24_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1126_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1127_run (by decide +kernel)

private def box27686_24_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1126_right.bind (run row27686Orientation.signs 8 0x71a881a77183817387a1873282a1a271))).map Grid.toRows)
private def box27686_24_gram1128_run0 : Option (Grid 12) := box27686_24_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1128_run0_eq : (box27686_24_gram1126_right.bind (run row27686Orientation.signs 8 0x71a881a77183817387a1873282a1a271)) = box27686_24_gram1128_run0 := by decide +kernel

private theorem box27686_24_gram1128_run : box27686_24_gram1126_right.bind (run row27686Orientation.signs 8 0x71a881a77183817387a1873282a1a271) = box27686_24_gram1128_run0 :=
  box27686_24_gram1128_run0_eq

def box27686_24_gram1128 : Tree 12 := .close 8 0x71a881a77183817387a1873282a1a271
private theorem box27686_24_gram1128_checked : box27686_24_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1126_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1128_run (by decide +kernel)

def box27686_24_gram1126 : Tree 12 := .split 18 0x32108273a271923121303210213032109230823021303210917321734371327187317031 1 10 (49315370295797) box27686_24_gram1127 box27686_24_gram1128
private theorem box27686_24_gram1126_checked : box27686_24_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1125_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1126_run box27686_24_gram1126_left_eq box27686_24_gram1126_right_eq box27686_24_gram1127_checked box27686_24_gram1128_checked

private def box27686_24_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1125_right.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_24_gram1129_run0 : Option (Grid 12) := box27686_24_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1129_run0_eq : (box27686_24_gram1125_right.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_24_gram1129_run0 := by decide +kernel

private theorem box27686_24_gram1129_run : box27686_24_gram1125_right.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_24_gram1129_run0 :=
  box27686_24_gram1129_run0_eq

private def box27686_24_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1129_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram1129_left : Option (Grid 12) := box27686_24_gram1129_leftRows.map Grid.ofRows
private theorem box27686_24_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1129_run0 0 0 1 10 (49315370295797) false = box27686_24_gram1129_left := by decide +kernel

private def box27686_24_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1129_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram1129_right : Option (Grid 12) := box27686_24_gram1129_rightRows.map Grid.ofRows
private theorem box27686_24_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1129_run0 0 0 1 10 (49315370295797) true = box27686_24_gram1129_right := by decide +kernel

private def box27686_24_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1129_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_24_gram1130_run0 : Option (Grid 12) := box27686_24_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1130_run0_eq : (box27686_24_gram1129_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_24_gram1130_run0 := by decide +kernel

private theorem box27686_24_gram1130_run : box27686_24_gram1129_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_24_gram1130_run0 :=
  box27686_24_gram1130_run0_eq

def box27686_24_gram1130 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_24_gram1130_checked : box27686_24_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1129_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1130_run (by decide +kernel)

private def box27686_24_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1129_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_24_gram1131_run0 : Option (Grid 12) := box27686_24_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1131_run0_eq : (box27686_24_gram1129_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_24_gram1131_run0 := by decide +kernel

private theorem box27686_24_gram1131_run : box27686_24_gram1129_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_24_gram1131_run0 :=
  box27686_24_gram1131_run0_eq

private def box27686_24_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1131_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1131_left : Option (Grid 12) := box27686_24_gram1131_leftRows.map Grid.ofRows
private theorem box27686_24_gram1131_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1131_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1131_left := by decide +kernel

private def box27686_24_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1131_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1131_right : Option (Grid 12) := box27686_24_gram1131_rightRows.map Grid.ofRows
private theorem box27686_24_gram1131_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1131_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1131_right := by decide +kernel

private def box27686_24_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1131_left.bind (run row27686Orientation.signs 10 0x87a187418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_24_gram1132_run0 : Option (Grid 12) := box27686_24_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1132_run0_eq : (box27686_24_gram1131_left.bind (run row27686Orientation.signs 10 0x87a187418490983084a78173807387a187a3a371)) = box27686_24_gram1132_run0 := by decide +kernel

private theorem box27686_24_gram1132_run : box27686_24_gram1131_left.bind (run row27686Orientation.signs 10 0x87a187418490983084a78173807387a187a3a371) = box27686_24_gram1132_run0 :=
  box27686_24_gram1132_run0_eq

def box27686_24_gram1132 : Tree 12 := .close 10 0x87a187418490983084a78173807387a187a3a371
private theorem box27686_24_gram1132_checked : box27686_24_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1131_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1132_run (by decide +kernel)

private def box27686_24_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1131_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_24_gram1133_run0 : Option (Grid 12) := box27686_24_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1133_run0_eq : (box27686_24_gram1131_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_24_gram1133_run0 := by decide +kernel

private theorem box27686_24_gram1133_run : box27686_24_gram1131_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_24_gram1133_run0 :=
  box27686_24_gram1133_run0_eq

def box27686_24_gram1133 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_24_gram1133_checked : box27686_24_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1131_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1133_run (by decide +kernel)

def box27686_24_gram1131 : Tree 12 := .split 2 0xa341a471 3 7 (78370006716073) box27686_24_gram1132 box27686_24_gram1133
private theorem box27686_24_gram1131_checked : box27686_24_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1129_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1131_run box27686_24_gram1131_left_eq box27686_24_gram1131_right_eq box27686_24_gram1132_checked box27686_24_gram1133_checked

def box27686_24_gram1129 : Tree 12 := .split 3 0x847143717031 1 10 (49315370295797) box27686_24_gram1130 box27686_24_gram1131
private theorem box27686_24_gram1129_checked : box27686_24_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1125_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1129_run box27686_24_gram1129_left_eq box27686_24_gram1129_right_eq box27686_24_gram1130_checked box27686_24_gram1131_checked

def box27686_24_gram1125 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram1126 box27686_24_gram1129
private theorem box27686_24_gram1125_checked : box27686_24_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1124_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1125_run box27686_24_gram1125_left_eq box27686_24_gram1125_right_eq box27686_24_gram1126_checked box27686_24_gram1129_checked

private def box27686_24_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1124_right.bind (run row27686Orientation.signs 15 0x321082a1a2712130321021303210827321303210a2512130321021733271))).map Grid.toRows)
private def box27686_24_gram1134_run0 : Option (Grid 12) := box27686_24_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1134_run0_eq : (box27686_24_gram1124_right.bind (run row27686Orientation.signs 15 0x321082a1a2712130321021303210827321303210a2512130321021733271)) = box27686_24_gram1134_run0 := by decide +kernel

private theorem box27686_24_gram1134_run : box27686_24_gram1124_right.bind (run row27686Orientation.signs 15 0x321082a1a2712130321021303210827321303210a2512130321021733271) = box27686_24_gram1134_run0 :=
  box27686_24_gram1134_run0_eq

private def box27686_24_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1134_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram1134_left : Option (Grid 12) := box27686_24_gram1134_leftRows.map Grid.ofRows
private theorem box27686_24_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1134_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram1134_left := by decide +kernel

private def box27686_24_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1134_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram1134_right : Option (Grid 12) := box27686_24_gram1134_rightRows.map Grid.ofRows
private theorem box27686_24_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1134_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram1134_right := by decide +kernel

private def box27686_24_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1134_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_24_gram1135_run0 : Option (Grid 12) := box27686_24_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1135_run0_eq : (box27686_24_gram1134_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_24_gram1135_run0 := by decide +kernel

private theorem box27686_24_gram1135_run : box27686_24_gram1134_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_24_gram1135_run0 :=
  box27686_24_gram1135_run0_eq

def box27686_24_gram1135 : Tree 12 := .close 1 0x3271
private theorem box27686_24_gram1135_checked : box27686_24_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1134_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1135_run (by decide +kernel)

private def box27686_24_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1134_right.bind (run row27686Orientation.signs 4 0x71a887a187318721))).map Grid.toRows)
private def box27686_24_gram1136_run0 : Option (Grid 12) := box27686_24_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1136_run0_eq : (box27686_24_gram1134_right.bind (run row27686Orientation.signs 4 0x71a887a187318721)) = box27686_24_gram1136_run0 := by decide +kernel

private theorem box27686_24_gram1136_run : box27686_24_gram1134_right.bind (run row27686Orientation.signs 4 0x71a887a187318721) = box27686_24_gram1136_run0 :=
  box27686_24_gram1136_run0_eq

def box27686_24_gram1136 : Tree 12 := .close 4 0x71a887a187318721
private theorem box27686_24_gram1136_checked : box27686_24_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1134_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1136_run (by decide +kernel)

def box27686_24_gram1134 : Tree 12 := .split 15 0x321082a1a2712130321021303210827321303210a2512130321021733271 1 7 (-94769787918477) box27686_24_gram1135 box27686_24_gram1136
private theorem box27686_24_gram1134_checked : box27686_24_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1124_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1134_run box27686_24_gram1134_left_eq box27686_24_gram1134_right_eq box27686_24_gram1135_checked box27686_24_gram1136_checked

def box27686_24_gram1124 : Tree 12 := .split 0 0x0 3 7 (90191445375991) box27686_24_gram1125 box27686_24_gram1134
private theorem box27686_24_gram1124_checked : box27686_24_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1123_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1124_run box27686_24_gram1124_left_eq box27686_24_gram1124_right_eq box27686_24_gram1125_checked box27686_24_gram1134_checked

private def box27686_24_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1123_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
private def box27686_24_gram1137_run0 : Option (Grid 12) := box27686_24_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1137_run0_eq : (box27686_24_gram1123_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_24_gram1137_run0 := by decide +kernel

private theorem box27686_24_gram1137_run : box27686_24_gram1123_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_24_gram1137_run0 :=
  box27686_24_gram1137_run0_eq

private def box27686_24_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1137_run0 0 0 3 7 (90191445375991) false).map Grid.toRows)
private def box27686_24_gram1137_left : Option (Grid 12) := box27686_24_gram1137_leftRows.map Grid.ofRows
private theorem box27686_24_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1137_run0 0 0 3 7 (90191445375991) false = box27686_24_gram1137_left := by decide +kernel

private def box27686_24_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1137_run0 0 0 3 7 (90191445375991) true).map Grid.toRows)
private def box27686_24_gram1137_right : Option (Grid 12) := box27686_24_gram1137_rightRows.map Grid.ofRows
private theorem box27686_24_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1137_run0 0 0 3 7 (90191445375991) true = box27686_24_gram1137_right := by decide +kernel

private theorem box27686_24_gram1138_run : box27686_24_gram1137_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1137_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1137_left

private def box27686_24_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1137_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram1138_left : Option (Grid 12) := box27686_24_gram1138_leftRows.map Grid.ofRows
private theorem box27686_24_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1137_left 0 0 1 7 (-94769787918477) false = box27686_24_gram1138_left := by decide +kernel

private def box27686_24_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1137_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram1138_right : Option (Grid 12) := box27686_24_gram1138_rightRows.map Grid.ofRows
private theorem box27686_24_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1137_left 0 0 1 7 (-94769787918477) true = box27686_24_gram1138_right := by decide +kernel

private def box27686_24_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1138_left.bind (run row27686Orientation.signs 17 0x21303210213032102130321092302130a974a2738073a37143713271973187317031))).map Grid.toRows)
private def box27686_24_gram1139_run0 : Option (Grid 12) := box27686_24_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1139_run0_eq : (box27686_24_gram1138_left.bind (run row27686Orientation.signs 17 0x21303210213032102130321092302130a974a2738073a37143713271973187317031)) = box27686_24_gram1139_run0 := by decide +kernel

private theorem box27686_24_gram1139_run : box27686_24_gram1138_left.bind (run row27686Orientation.signs 17 0x21303210213032102130321092302130a974a2738073a37143713271973187317031) = box27686_24_gram1139_run0 :=
  box27686_24_gram1139_run0_eq

private def box27686_24_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1139_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram1139_left : Option (Grid 12) := box27686_24_gram1139_leftRows.map Grid.ofRows
private theorem box27686_24_gram1139_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1139_run0 0 0 1 10 (94769787918475) false = box27686_24_gram1139_left := by decide +kernel

private def box27686_24_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1139_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram1139_right : Option (Grid 12) := box27686_24_gram1139_rightRows.map Grid.ofRows
private theorem box27686_24_gram1139_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1139_run0 0 0 1 10 (94769787918475) true = box27686_24_gram1139_right := by decide +kernel

private def box27686_24_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1139_left.bind (run row27686Orientation.signs 9 0x40314351a051a321507375a154a1a471a271))).map Grid.toRows)
private def box27686_24_gram1140_run0 : Option (Grid 12) := box27686_24_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1140_run0_eq : (box27686_24_gram1139_left.bind (run row27686Orientation.signs 9 0x40314351a051a321507375a154a1a471a271)) = box27686_24_gram1140_run0 := by decide +kernel

private theorem box27686_24_gram1140_run : box27686_24_gram1139_left.bind (run row27686Orientation.signs 9 0x40314351a051a321507375a154a1a471a271) = box27686_24_gram1140_run0 :=
  box27686_24_gram1140_run0_eq

private def box27686_24_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1140_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1140_left : Option (Grid 12) := box27686_24_gram1140_leftRows.map Grid.ofRows
private theorem box27686_24_gram1140_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1140_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1140_left := by decide +kernel

private def box27686_24_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1140_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1140_right : Option (Grid 12) := box27686_24_gram1140_rightRows.map Grid.ofRows
private theorem box27686_24_gram1140_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1140_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1140_right := by decide +kernel

private def box27686_24_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1140_left.bind (run row27686Orientation.signs 5 0x40319830807343717031))).map Grid.toRows)
private def box27686_24_gram1141_run0 : Option (Grid 12) := box27686_24_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1141_run0_eq : (box27686_24_gram1140_left.bind (run row27686Orientation.signs 5 0x40319830807343717031)) = box27686_24_gram1141_run0 := by decide +kernel

private theorem box27686_24_gram1141_run : box27686_24_gram1140_left.bind (run row27686Orientation.signs 5 0x40319830807343717031) = box27686_24_gram1141_run0 :=
  box27686_24_gram1141_run0_eq

private def box27686_24_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1141_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1141_left : Option (Grid 12) := box27686_24_gram1141_leftRows.map Grid.ofRows
private theorem box27686_24_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1141_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1141_left := by decide +kernel

private def box27686_24_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1141_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1141_right : Option (Grid 12) := box27686_24_gram1141_rightRows.map Grid.ofRows
private theorem box27686_24_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1141_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1141_right := by decide +kernel

private def box27686_24_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1141_left.bind (run row27686Orientation.signs 31 0xa98282a1a281a27182719841923187a084a08490a940984082302130321084a781a7917487a38493a983827391732173a0738073a471a371327187317031))).map Grid.toRows)
private def box27686_24_gram1142_run0 : Option (Grid 12) := box27686_24_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1142_run0_eq : (box27686_24_gram1141_left.bind (run row27686Orientation.signs 31 0xa98282a1a281a27182719841923187a084a08490a940984082302130321084a781a7917487a38493a983827391732173a0738073a471a371327187317031)) = box27686_24_gram1142_run0 := by decide +kernel

private theorem box27686_24_gram1142_run : box27686_24_gram1141_left.bind (run row27686Orientation.signs 31 0xa98282a1a281a27182719841923187a084a08490a940984082302130321084a781a7917487a38493a983827391732173a0738073a471a371327187317031) = box27686_24_gram1142_run0 :=
  box27686_24_gram1142_run0_eq

def box27686_24_gram1142 : Tree 12 := .close 31 0xa98282a1a281a27182719841923187a084a08490a940984082302130321084a781a7917487a38493a983827391732173a0738073a471a371327187317031
private theorem box27686_24_gram1142_checked : box27686_24_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1141_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1142_run (by decide +kernel)

private def box27686_24_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1141_right.bind (run row27686Orientation.signs 12 0x8074849387a14031984084a787a38493a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1143_run0 : Option (Grid 12) := box27686_24_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1143_run0_eq : (box27686_24_gram1141_right.bind (run row27686Orientation.signs 12 0x8074849387a14031984084a787a38493a471a37143717031)) = box27686_24_gram1143_run0 := by decide +kernel

private theorem box27686_24_gram1143_run : box27686_24_gram1141_right.bind (run row27686Orientation.signs 12 0x8074849387a14031984084a787a38493a471a37143717031) = box27686_24_gram1143_run0 :=
  box27686_24_gram1143_run0_eq

def box27686_24_gram1143 : Tree 12 := .close 12 0x8074849387a14031984084a787a38493a471a37143717031
private theorem box27686_24_gram1143_checked : box27686_24_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1141_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1143_run (by decide +kernel)

def box27686_24_gram1141 : Tree 12 := .split 5 0x40319830807343717031 1 7 (-106133392324147) box27686_24_gram1142 box27686_24_gram1143
private theorem box27686_24_gram1141_checked : box27686_24_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1140_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1141_run box27686_24_gram1141_left_eq box27686_24_gram1141_right_eq box27686_24_gram1142_checked box27686_24_gram1143_checked

private def box27686_24_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1140_right.bind (run row27686Orientation.signs 15 0x907497839083807387a19841843187a084a084a79173a073807387317031))).map Grid.toRows)
private def box27686_24_gram1144_run0 : Option (Grid 12) := box27686_24_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1144_run0_eq : (box27686_24_gram1140_right.bind (run row27686Orientation.signs 15 0x907497839083807387a19841843187a084a084a79173a073807387317031)) = box27686_24_gram1144_run0 := by decide +kernel

private theorem box27686_24_gram1144_run : box27686_24_gram1140_right.bind (run row27686Orientation.signs 15 0x907497839083807387a19841843187a084a084a79173a073807387317031) = box27686_24_gram1144_run0 :=
  box27686_24_gram1144_run0_eq

def box27686_24_gram1144 : Tree 12 := .close 15 0x907497839083807387a19841843187a084a084a79173a073807387317031
private theorem box27686_24_gram1144_checked : box27686_24_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1140_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1144_run (by decide +kernel)

def box27686_24_gram1140 : Tree 12 := .split 9 0x40314351a051a321507375a154a1a471a271 3 7 (78370006716073) box27686_24_gram1141 box27686_24_gram1144
private theorem box27686_24_gram1140_checked : box27686_24_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1139_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1140_run box27686_24_gram1140_left_eq box27686_24_gram1140_right_eq box27686_24_gram1141_checked box27686_24_gram1144_checked

private def box27686_24_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1139_right.bind (run row27686Orientation.signs 16 0xa9839840849398408493a34140314351a051a32184a7507375a154a1a471a271))).map Grid.toRows)
private def box27686_24_gram1145_run0 : Option (Grid 12) := box27686_24_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1145_run0_eq : (box27686_24_gram1139_right.bind (run row27686Orientation.signs 16 0xa9839840849398408493a34140314351a051a32184a7507375a154a1a471a271)) = box27686_24_gram1145_run0 := by decide +kernel

private theorem box27686_24_gram1145_run : box27686_24_gram1139_right.bind (run row27686Orientation.signs 16 0xa9839840849398408493a34140314351a051a32184a7507375a154a1a471a271) = box27686_24_gram1145_run0 :=
  box27686_24_gram1145_run0_eq

private def box27686_24_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1145_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1145_left : Option (Grid 12) := box27686_24_gram1145_leftRows.map Grid.ofRows
private theorem box27686_24_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1145_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1145_left := by decide +kernel

private def box27686_24_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1145_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1145_right : Option (Grid 12) := box27686_24_gram1145_rightRows.map Grid.ofRows
private theorem box27686_24_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1145_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1145_right := by decide +kernel

private def box27686_24_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1145_left.bind (run row27686Orientation.signs 22 0xa174a490a980984090a8a084807387a08490a9809840807387a084a0a983807387a0a9409830a07380737031))).map Grid.toRows)
private def box27686_24_gram1146_run0 : Option (Grid 12) := box27686_24_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1146_run0_eq : (box27686_24_gram1145_left.bind (run row27686Orientation.signs 22 0xa174a490a980984090a8a084807387a08490a9809840807387a084a0a983807387a0a9409830a07380737031)) = box27686_24_gram1146_run0 := by decide +kernel

private theorem box27686_24_gram1146_run : box27686_24_gram1145_left.bind (run row27686Orientation.signs 22 0xa174a490a980984090a8a084807387a08490a9809840807387a084a0a983807387a0a9409830a07380737031) = box27686_24_gram1146_run0 :=
  box27686_24_gram1146_run0_eq

def box27686_24_gram1146 : Tree 12 := .close 22 0xa174a490a980984090a8a084807387a08490a9809840807387a084a0a983807387a0a9409830a07380737031
private theorem box27686_24_gram1146_checked : box27686_24_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1145_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1146_run (by decide +kernel)

private def box27686_24_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1145_right.bind (run row27686Orientation.signs 19 0x913090a88073984398a087a084a08490a940984084a784939173a07380737032437187317031))).map Grid.toRows)
private def box27686_24_gram1147_run0 : Option (Grid 12) := box27686_24_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1147_run0_eq : (box27686_24_gram1145_right.bind (run row27686Orientation.signs 19 0x913090a88073984398a087a084a08490a940984084a784939173a07380737032437187317031)) = box27686_24_gram1147_run0 := by decide +kernel

private theorem box27686_24_gram1147_run : box27686_24_gram1145_right.bind (run row27686Orientation.signs 19 0x913090a88073984398a087a084a08490a940984084a784939173a07380737032437187317031) = box27686_24_gram1147_run0 :=
  box27686_24_gram1147_run0_eq

def box27686_24_gram1147 : Tree 12 := .close 19 0x913090a88073984398a087a084a08490a940984084a784939173a07380737032437187317031
private theorem box27686_24_gram1147_checked : box27686_24_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1145_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1147_run (by decide +kernel)

def box27686_24_gram1145 : Tree 12 := .split 16 0xa9839840849398408493a34140314351a051a32184a7507375a154a1a471a271 3 7 (78370006716073) box27686_24_gram1146 box27686_24_gram1147
private theorem box27686_24_gram1145_checked : box27686_24_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1139_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1145_run box27686_24_gram1145_left_eq box27686_24_gram1145_right_eq box27686_24_gram1146_checked box27686_24_gram1147_checked

def box27686_24_gram1139 : Tree 12 := .split 17 0x21303210213032102130321092302130a974a2738073a37143713271973187317031 1 10 (94769787918475) box27686_24_gram1140 box27686_24_gram1145
private theorem box27686_24_gram1139_checked : box27686_24_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1138_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1139_run box27686_24_gram1139_left_eq box27686_24_gram1139_right_eq box27686_24_gram1140_checked box27686_24_gram1145_checked

private def box27686_24_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1138_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram1148_run0 : Option (Grid 12) := box27686_24_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1148_run0_eq : (box27686_24_gram1138_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram1148_run0 := by decide +kernel

private theorem box27686_24_gram1148_run : box27686_24_gram1138_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram1148_run0 :=
  box27686_24_gram1148_run0_eq

private def box27686_24_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1148_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram1148_left : Option (Grid 12) := box27686_24_gram1148_leftRows.map Grid.ofRows
private theorem box27686_24_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1148_run0 0 0 1 10 (94769787918475) false = box27686_24_gram1148_left := by decide +kernel

private def box27686_24_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1148_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram1148_right : Option (Grid 12) := box27686_24_gram1148_rightRows.map Grid.ofRows
private theorem box27686_24_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1148_run0 0 0 1 10 (94769787918475) true = box27686_24_gram1148_right := by decide +kernel

private def box27686_24_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1148_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_24_gram1149_run0 : Option (Grid 12) := box27686_24_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1149_run0_eq : (box27686_24_gram1148_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_24_gram1149_run0 := by decide +kernel

private theorem box27686_24_gram1149_run : box27686_24_gram1148_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_24_gram1149_run0 :=
  box27686_24_gram1149_run0_eq

private def box27686_24_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1149_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1149_left : Option (Grid 12) := box27686_24_gram1149_leftRows.map Grid.ofRows
private theorem box27686_24_gram1149_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1149_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1149_left := by decide +kernel

private def box27686_24_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1149_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1149_right : Option (Grid 12) := box27686_24_gram1149_rightRows.map Grid.ofRows
private theorem box27686_24_gram1149_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1149_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1149_right := by decide +kernel

private def box27686_24_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1149_left.bind (run row27686Orientation.signs 6 0x9741403187a39173a3714371))).map Grid.toRows)
private def box27686_24_gram1150_run0 : Option (Grid 12) := box27686_24_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1150_run0_eq : (box27686_24_gram1149_left.bind (run row27686Orientation.signs 6 0x9741403187a39173a3714371)) = box27686_24_gram1150_run0 := by decide +kernel

private theorem box27686_24_gram1150_run : box27686_24_gram1149_left.bind (run row27686Orientation.signs 6 0x9741403187a39173a3714371) = box27686_24_gram1150_run0 :=
  box27686_24_gram1150_run0_eq

private def box27686_24_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1150_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1150_left : Option (Grid 12) := box27686_24_gram1150_leftRows.map Grid.ofRows
private theorem box27686_24_gram1150_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1150_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1150_left := by decide +kernel

private def box27686_24_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1150_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1150_right : Option (Grid 12) := box27686_24_gram1150_rightRows.map Grid.ofRows
private theorem box27686_24_gram1150_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1150_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1150_right := by decide +kernel

private def box27686_24_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1150_left.bind (run row27686Orientation.signs 11 0x9074978387a198714031974087a39143a37143717031))).map Grid.toRows)
private def box27686_24_gram1151_run0 : Option (Grid 12) := box27686_24_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1151_run0_eq : (box27686_24_gram1150_left.bind (run row27686Orientation.signs 11 0x9074978387a198714031974087a39143a37143717031)) = box27686_24_gram1151_run0 := by decide +kernel

private theorem box27686_24_gram1151_run : box27686_24_gram1150_left.bind (run row27686Orientation.signs 11 0x9074978387a198714031974087a39143a37143717031) = box27686_24_gram1151_run0 :=
  box27686_24_gram1151_run0_eq

def box27686_24_gram1151 : Tree 12 := .close 11 0x9074978387a198714031974087a39143a37143717031
private theorem box27686_24_gram1151_checked : box27686_24_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1150_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1151_run (by decide +kernel)

private def box27686_24_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1150_right.bind (run row27686Orientation.signs 10 0x817484a08490983084938173a073807387a17031))).map Grid.toRows)
private def box27686_24_gram1152_run0 : Option (Grid 12) := box27686_24_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1152_run0_eq : (box27686_24_gram1150_right.bind (run row27686Orientation.signs 10 0x817484a08490983084938173a073807387a17031)) = box27686_24_gram1152_run0 := by decide +kernel

private theorem box27686_24_gram1152_run : box27686_24_gram1150_right.bind (run row27686Orientation.signs 10 0x817484a08490983084938173a073807387a17031) = box27686_24_gram1152_run0 :=
  box27686_24_gram1152_run0_eq

def box27686_24_gram1152 : Tree 12 := .close 10 0x817484a08490983084938173a073807387a17031
private theorem box27686_24_gram1152_checked : box27686_24_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1150_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1152_run (by decide +kernel)

def box27686_24_gram1150 : Tree 12 := .split 6 0x9741403187a39173a3714371 1 7 (-83406183512807) box27686_24_gram1151 box27686_24_gram1152
private theorem box27686_24_gram1150_checked : box27686_24_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1149_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1150_run box27686_24_gram1150_left_eq box27686_24_gram1150_right_eq box27686_24_gram1151_checked box27686_24_gram1152_checked

private def box27686_24_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1149_right.bind (run row27686Orientation.signs 5 0x40319830807343717031))).map Grid.toRows)
private def box27686_24_gram1153_run0 : Option (Grid 12) := box27686_24_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1153_run0_eq : (box27686_24_gram1149_right.bind (run row27686Orientation.signs 5 0x40319830807343717031)) = box27686_24_gram1153_run0 := by decide +kernel

private theorem box27686_24_gram1153_run : box27686_24_gram1149_right.bind (run row27686Orientation.signs 5 0x40319830807343717031) = box27686_24_gram1153_run0 :=
  box27686_24_gram1153_run0_eq

private def box27686_24_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1153_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1153_left : Option (Grid 12) := box27686_24_gram1153_leftRows.map Grid.ofRows
private theorem box27686_24_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1153_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1153_left := by decide +kernel

private def box27686_24_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1153_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1153_right : Option (Grid 12) := box27686_24_gram1153_rightRows.map Grid.ofRows
private theorem box27686_24_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1153_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1153_right := by decide +kernel

private def box27686_24_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1153_left.bind (run row27686Orientation.signs 15 0x907497839083807387a14031984084a787a38493a471a371437187317031))).map Grid.toRows)
private def box27686_24_gram1154_run0 : Option (Grid 12) := box27686_24_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1154_run0_eq : (box27686_24_gram1153_left.bind (run row27686Orientation.signs 15 0x907497839083807387a14031984084a787a38493a471a371437187317031)) = box27686_24_gram1154_run0 := by decide +kernel

private theorem box27686_24_gram1154_run : box27686_24_gram1153_left.bind (run row27686Orientation.signs 15 0x907497839083807387a14031984084a787a38493a471a371437187317031) = box27686_24_gram1154_run0 :=
  box27686_24_gram1154_run0_eq

def box27686_24_gram1154 : Tree 12 := .close 15 0x907497839083807387a14031984084a787a38493a471a371437187317031
private theorem box27686_24_gram1154_checked : box27686_24_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1153_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1154_run (by decide +kernel)

private def box27686_24_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1153_right.bind (run row27686Orientation.signs 24 0x10a550a4a184a08481748493807387a184a1847154714031984084a787a38493a073807375a1a471a371437187317031))).map Grid.toRows)
private def box27686_24_gram1155_run0 : Option (Grid 12) := box27686_24_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1155_run0_eq : (box27686_24_gram1153_right.bind (run row27686Orientation.signs 24 0x10a550a4a184a08481748493807387a184a1847154714031984084a787a38493a073807375a1a471a371437187317031)) = box27686_24_gram1155_run0 := by decide +kernel

private theorem box27686_24_gram1155_run : box27686_24_gram1153_right.bind (run row27686Orientation.signs 24 0x10a550a4a184a08481748493807387a184a1847154714031984084a787a38493a073807375a1a471a371437187317031) = box27686_24_gram1155_run0 :=
  box27686_24_gram1155_run0_eq

def box27686_24_gram1155 : Tree 12 := .close 24 0x10a550a4a184a08481748493807387a184a1847154714031984084a787a38493a073807375a1a471a371437187317031
private theorem box27686_24_gram1155_checked : box27686_24_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1153_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1155_run (by decide +kernel)

def box27686_24_gram1153 : Tree 12 := .split 5 0x40319830807343717031 1 7 (-83406183512807) box27686_24_gram1154 box27686_24_gram1155
private theorem box27686_24_gram1153_checked : box27686_24_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1149_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1153_run box27686_24_gram1153_left_eq box27686_24_gram1153_right_eq box27686_24_gram1154_checked box27686_24_gram1155_checked

def box27686_24_gram1149 : Tree 12 := .split 3 0x435154a1a471 3 7 (78370006716073) box27686_24_gram1150 box27686_24_gram1153
private theorem box27686_24_gram1149_checked : box27686_24_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1148_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1149_run box27686_24_gram1149_left_eq box27686_24_gram1149_right_eq box27686_24_gram1150_checked box27686_24_gram1153_checked

private def box27686_24_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1148_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_24_gram1156_run0 : Option (Grid 12) := box27686_24_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1156_run0_eq : (box27686_24_gram1148_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_24_gram1156_run0 := by decide +kernel

private theorem box27686_24_gram1156_run : box27686_24_gram1148_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_24_gram1156_run0 :=
  box27686_24_gram1156_run0_eq

private def box27686_24_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1156_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1156_left : Option (Grid 12) := box27686_24_gram1156_leftRows.map Grid.ofRows
private theorem box27686_24_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1156_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1156_left := by decide +kernel

private def box27686_24_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1156_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1156_right : Option (Grid 12) := box27686_24_gram1156_rightRows.map Grid.ofRows
private theorem box27686_24_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1156_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1156_right := by decide +kernel

private def box27686_24_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1156_left.bind (run row27686Orientation.signs 3 0xa94197419173))).map Grid.toRows)
private def box27686_24_gram1157_run0 : Option (Grid 12) := box27686_24_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1157_run0_eq : (box27686_24_gram1156_left.bind (run row27686Orientation.signs 3 0xa94197419173)) = box27686_24_gram1157_run0 := by decide +kernel

private theorem box27686_24_gram1157_run : box27686_24_gram1156_left.bind (run row27686Orientation.signs 3 0xa94197419173) = box27686_24_gram1157_run0 :=
  box27686_24_gram1157_run0_eq

private def box27686_24_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1157_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1157_left : Option (Grid 12) := box27686_24_gram1157_leftRows.map Grid.ofRows
private theorem box27686_24_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1157_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1157_left := by decide +kernel

private def box27686_24_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1157_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1157_right : Option (Grid 12) := box27686_24_gram1157_rightRows.map Grid.ofRows
private theorem box27686_24_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1157_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1157_right := by decide +kernel

private def box27686_24_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1157_left.bind (run row27686Orientation.signs 28 0x9174978391839873817387a1874184a08493819398a0a940984097408073403184a084a787a39173a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_24_gram1158_run0 : Option (Grid 12) := box27686_24_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1158_run0_eq : (box27686_24_gram1157_left.bind (run row27686Orientation.signs 28 0x9174978391839873817387a1874184a08493819398a0a940984097408073403184a084a787a39173a07380739143a471a371437187317031)) = box27686_24_gram1158_run0 := by decide +kernel

private theorem box27686_24_gram1158_run : box27686_24_gram1157_left.bind (run row27686Orientation.signs 28 0x9174978391839873817387a1874184a08493819398a0a940984097408073403184a084a787a39173a07380739143a471a371437187317031) = box27686_24_gram1158_run0 :=
  box27686_24_gram1158_run0_eq

def box27686_24_gram1158 : Tree 12 := .close 28 0x9174978391839873817387a1874184a08493819398a0a940984097408073403184a084a787a39173a07380739143a471a371437187317031
private theorem box27686_24_gram1158_checked : box27686_24_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1157_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1158_run (by decide +kernel)

private def box27686_24_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1157_right.bind (run row27686Orientation.signs 31 0x987387a19731917481939783917387a1874191748493819397839843874198a084a084908493a983807387a198714031a94087a3a0739143a471a3714371))).map Grid.toRows)
private def box27686_24_gram1159_run0 : Option (Grid 12) := box27686_24_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1159_run0_eq : (box27686_24_gram1157_right.bind (run row27686Orientation.signs 31 0x987387a19731917481939783917387a1874191748493819397839843874198a084a084908493a983807387a198714031a94087a3a0739143a471a3714371)) = box27686_24_gram1159_run0 := by decide +kernel

private theorem box27686_24_gram1159_run : box27686_24_gram1157_right.bind (run row27686Orientation.signs 31 0x987387a19731917481939783917387a1874191748493819397839843874198a084a084908493a983807387a198714031a94087a3a0739143a471a3714371) = box27686_24_gram1159_run0 :=
  box27686_24_gram1159_run0_eq

def box27686_24_gram1159 : Tree 12 := .close 31 0x987387a19731917481939783917387a1874191748493819397839843874198a084a084908493a983807387a198714031a94087a3a0739143a471a3714371
private theorem box27686_24_gram1159_checked : box27686_24_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1157_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1159_run (by decide +kernel)

def box27686_24_gram1157 : Tree 12 := .split 3 0xa94197419173 1 7 (-83406183512807) box27686_24_gram1158 box27686_24_gram1159
private theorem box27686_24_gram1157_checked : box27686_24_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1156_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1157_run box27686_24_gram1157_left_eq box27686_24_gram1157_right_eq box27686_24_gram1158_checked box27686_24_gram1159_checked

private def box27686_24_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1156_right.bind (run row27686Orientation.signs 5 0xa9419830917380737031))).map Grid.toRows)
private def box27686_24_gram1160_run0 : Option (Grid 12) := box27686_24_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1160_run0_eq : (box27686_24_gram1156_right.bind (run row27686Orientation.signs 5 0xa9419830917380737031)) = box27686_24_gram1160_run0 := by decide +kernel

private theorem box27686_24_gram1160_run : box27686_24_gram1156_right.bind (run row27686Orientation.signs 5 0xa9419830917380737031) = box27686_24_gram1160_run0 :=
  box27686_24_gram1160_run0_eq

private def box27686_24_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1160_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1160_left : Option (Grid 12) := box27686_24_gram1160_leftRows.map Grid.ofRows
private theorem box27686_24_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1160_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1160_left := by decide +kernel

private def box27686_24_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1160_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1160_right : Option (Grid 12) := box27686_24_gram1160_rightRows.map Grid.ofRows
private theorem box27686_24_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1160_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1160_right := by decide +kernel

private def box27686_24_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1160_left.bind (run row27686Orientation.signs 32 0xa084807387a187a084a0849090a880a4a084807398a087a0a940a08484938073403198a087a084a0a940984084a787a38493a983a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_24_gram1161_run0 : Option (Grid 12) := box27686_24_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1161_run0_eq : (box27686_24_gram1160_left.bind (run row27686Orientation.signs 32 0xa084807387a187a084a0849090a880a4a084807398a087a0a940a08484938073403198a087a084a0a940984084a787a38493a983a0738073a471a371437187317031)) = box27686_24_gram1161_run0 := by decide +kernel

private def box27686_24_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1161_run0.bind (run row27686Orientation.signs 1 0xa084))).map Grid.toRows)
private def box27686_24_gram1161_run32 : Option (Grid 12) := box27686_24_gram1161_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1161_run32_eq : (box27686_24_gram1161_run0.bind (run row27686Orientation.signs 1 0xa084)) = box27686_24_gram1161_run32 := by decide +kernel

private theorem box27686_24_gram1161_run : box27686_24_gram1160_left.bind (run row27686Orientation.signs 33 0xa084807387a187a084a0849090a880a4a084807398a087a0a940a08484938073403198a087a084a0a940984084a787a38493a983a0738073a471a371437187317031) = box27686_24_gram1161_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa084807387a187a084a0849090a880a4a084807398a087a0a940a08484938073403198a087a084a0a940984084a787a38493a983a0738073a471a371437187317031 box27686_24_gram1161_run0_eq (box27686_24_gram1161_run32_eq)

def box27686_24_gram1161 : Tree 12 := .close 33 0xa084807387a187a084a0849090a880a4a084807398a087a0a940a08484938073403198a087a084a0a940984084a787a38493a983a0738073a471a371437187317031
private theorem box27686_24_gram1161_checked : box27686_24_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1161_run (by decide +kernel)

private def box27686_24_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1160_right.bind (run row27686Orientation.signs 27 0x108380a1a08481939173807387a18490a480917481939783984384a084909830807387a1403187a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1162_run0 : Option (Grid 12) := box27686_24_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1162_run0_eq : (box27686_24_gram1160_right.bind (run row27686Orientation.signs 27 0x108380a1a08481939173807387a18490a480917481939783984384a084909830807387a1403187a38493a0739143a471a37143717031)) = box27686_24_gram1162_run0 := by decide +kernel

private theorem box27686_24_gram1162_run : box27686_24_gram1160_right.bind (run row27686Orientation.signs 27 0x108380a1a08481939173807387a18490a480917481939783984384a084909830807387a1403187a38493a0739143a471a37143717031) = box27686_24_gram1162_run0 :=
  box27686_24_gram1162_run0_eq

def box27686_24_gram1162 : Tree 12 := .close 27 0x108380a1a08481939173807387a18490a480917481939783984384a084909830807387a1403187a38493a0739143a471a37143717031
private theorem box27686_24_gram1162_checked : box27686_24_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1162_run (by decide +kernel)

def box27686_24_gram1160 : Tree 12 := .split 5 0xa9419830917380737031 1 7 (-83406183512807) box27686_24_gram1161 box27686_24_gram1162
private theorem box27686_24_gram1160_checked : box27686_24_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1156_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1160_run box27686_24_gram1160_left_eq box27686_24_gram1160_right_eq box27686_24_gram1161_checked box27686_24_gram1162_checked

def box27686_24_gram1156 : Tree 12 := .split 3 0xa051507375a1 3 7 (78370006716073) box27686_24_gram1157 box27686_24_gram1160
private theorem box27686_24_gram1156_checked : box27686_24_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1148_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1156_run box27686_24_gram1156_left_eq box27686_24_gram1156_right_eq box27686_24_gram1157_checked box27686_24_gram1160_checked

def box27686_24_gram1148 : Tree 12 := .split 1 0x7031 1 10 (94769787918475) box27686_24_gram1149 box27686_24_gram1156
private theorem box27686_24_gram1148_checked : box27686_24_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1138_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1148_run box27686_24_gram1148_left_eq box27686_24_gram1148_right_eq box27686_24_gram1149_checked box27686_24_gram1156_checked

def box27686_24_gram1138 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram1139 box27686_24_gram1148
private theorem box27686_24_gram1138_checked : box27686_24_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1137_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1138_run box27686_24_gram1138_left_eq box27686_24_gram1138_right_eq box27686_24_gram1139_checked box27686_24_gram1148_checked

private def box27686_24_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1137_right.bind (run row27686Orientation.signs 13 0x213032108273213032102130321021303210a273823021303271))).map Grid.toRows)
private def box27686_24_gram1163_run0 : Option (Grid 12) := box27686_24_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1163_run0_eq : (box27686_24_gram1137_right.bind (run row27686Orientation.signs 13 0x213032108273213032102130321021303210a273823021303271)) = box27686_24_gram1163_run0 := by decide +kernel

private theorem box27686_24_gram1163_run : box27686_24_gram1137_right.bind (run row27686Orientation.signs 13 0x213032108273213032102130321021303210a273823021303271) = box27686_24_gram1163_run0 :=
  box27686_24_gram1163_run0_eq

private def box27686_24_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1163_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram1163_left : Option (Grid 12) := box27686_24_gram1163_leftRows.map Grid.ofRows
private theorem box27686_24_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1163_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram1163_left := by decide +kernel

private def box27686_24_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1163_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram1163_right : Option (Grid 12) := box27686_24_gram1163_rightRows.map Grid.ofRows
private theorem box27686_24_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1163_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram1163_right := by decide +kernel

private def box27686_24_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1163_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_24_gram1164_run0 : Option (Grid 12) := box27686_24_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1164_run0_eq : (box27686_24_gram1163_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_24_gram1164_run0 := by decide +kernel

private theorem box27686_24_gram1164_run : box27686_24_gram1163_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_24_gram1164_run0 :=
  box27686_24_gram1164_run0_eq

def box27686_24_gram1164 : Tree 12 := .close 1 0x3271
private theorem box27686_24_gram1164_checked : box27686_24_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1163_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1164_run (by decide +kernel)

private def box27686_24_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1163_right.bind (run row27686Orientation.signs 8 0x98308073507375a1a471a27187317031))).map Grid.toRows)
private def box27686_24_gram1165_run0 : Option (Grid 12) := box27686_24_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1165_run0_eq : (box27686_24_gram1163_right.bind (run row27686Orientation.signs 8 0x98308073507375a1a471a27187317031)) = box27686_24_gram1165_run0 := by decide +kernel

private theorem box27686_24_gram1165_run : box27686_24_gram1163_right.bind (run row27686Orientation.signs 8 0x98308073507375a1a471a27187317031) = box27686_24_gram1165_run0 :=
  box27686_24_gram1165_run0_eq

private def box27686_24_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1165_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram1165_left : Option (Grid 12) := box27686_24_gram1165_leftRows.map Grid.ofRows
private theorem box27686_24_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1165_run0 0 0 1 10 (94769787918475) false = box27686_24_gram1165_left := by decide +kernel

private def box27686_24_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1165_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram1165_right : Option (Grid 12) := box27686_24_gram1165_rightRows.map Grid.ofRows
private theorem box27686_24_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1165_run0 0 0 1 10 (94769787918475) true = box27686_24_gram1165_right := by decide +kernel

private def box27686_24_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1165_left.bind (run row27686Orientation.signs 26 0xa9719731a98091809810a0879174978370838173807387a1a08198a0a9409830a983a073807387a282a1a471a271a051a941a321))).map Grid.toRows)
private def box27686_24_gram1166_run0 : Option (Grid 12) := box27686_24_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1166_run0_eq : (box27686_24_gram1165_left.bind (run row27686Orientation.signs 26 0xa9719731a98091809810a0879174978370838173807387a1a08198a0a9409830a983a073807387a282a1a471a271a051a941a321)) = box27686_24_gram1166_run0 := by decide +kernel

private theorem box27686_24_gram1166_run : box27686_24_gram1165_left.bind (run row27686Orientation.signs 26 0xa9719731a98091809810a0879174978370838173807387a1a08198a0a9409830a983a073807387a282a1a471a271a051a941a321) = box27686_24_gram1166_run0 :=
  box27686_24_gram1166_run0_eq

def box27686_24_gram1166 : Tree 12 := .close 26 0xa9719731a98091809810a0879174978370838173807387a1a08198a0a9409830a983a073807387a282a1a471a271a051a941a321
private theorem box27686_24_gram1166_checked : box27686_24_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1165_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1166_run (by decide +kernel)

private def box27686_24_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1165_right.bind (run row27686Orientation.signs 7 0x84934351a05184a7507375a154a1))).map Grid.toRows)
private def box27686_24_gram1167_run0 : Option (Grid 12) := box27686_24_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1167_run0_eq : (box27686_24_gram1165_right.bind (run row27686Orientation.signs 7 0x84934351a05184a7507375a154a1)) = box27686_24_gram1167_run0 := by decide +kernel

private theorem box27686_24_gram1167_run : box27686_24_gram1165_right.bind (run row27686Orientation.signs 7 0x84934351a05184a7507375a154a1) = box27686_24_gram1167_run0 :=
  box27686_24_gram1167_run0_eq

private def box27686_24_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1167_run0 0 0 3 7 (102012884035909) false).map Grid.toRows)
private def box27686_24_gram1167_left : Option (Grid 12) := box27686_24_gram1167_leftRows.map Grid.ofRows
private theorem box27686_24_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1167_run0 0 0 3 7 (102012884035909) false = box27686_24_gram1167_left := by decide +kernel

private def box27686_24_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1167_run0 0 0 3 7 (102012884035909) true).map Grid.toRows)
private def box27686_24_gram1167_right : Option (Grid 12) := box27686_24_gram1167_rightRows.map Grid.ofRows
private theorem box27686_24_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1167_run0 0 0 3 7 (102012884035909) true = box27686_24_gram1167_right := by decide +kernel

private def box27686_24_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1167_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984081939173408184a08490984091749783807387a187a09840807387a0807387a0807387a084a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_24_gram1168_run0 : Option (Grid 12) := box27686_24_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1168_run0_eq : (box27686_24_gram1167_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984081939173408184a08490984091749783807387a187a09840807387a0807387a0807387a084a0807387a0807387a0807387a0a0738073a3717031)) = box27686_24_gram1168_run0 := by decide +kernel

private def box27686_24_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1168_run0.bind (run row27686Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box27686_24_gram1168_run32 : Option (Grid 12) := box27686_24_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1168_run32_eq : (box27686_24_gram1168_run0.bind (run row27686Orientation.signs 2 0x81748173)) = box27686_24_gram1168_run32 := by decide +kernel

private theorem box27686_24_gram1168_run : box27686_24_gram1167_left.bind (run row27686Orientation.signs 34 0x8174817387a18490984081939173408184a08490984091749783807387a187a09840807387a0807387a0807387a084a0807387a0807387a0807387a0a0738073a3717031) = box27686_24_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8174817387a18490984081939173408184a08490984091749783807387a187a09840807387a0807387a0807387a084a0807387a0807387a0807387a0a0738073a3717031 box27686_24_gram1168_run0_eq (box27686_24_gram1168_run32_eq)

def box27686_24_gram1168 : Tree 12 := .close 34 0x8174817387a18490984081939173408184a08490984091749783807387a187a09840807387a0807387a0807387a084a0807387a0807387a0807387a0a0738073a3717031
private theorem box27686_24_gram1168_checked : box27686_24_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1167_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1168_run (by decide +kernel)

private def box27686_24_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1167_right.bind (run row27686Orientation.signs 12 0x71a881a771a5a17587a387317531a32171a5a37532717531))).map Grid.toRows)
private def box27686_24_gram1169_run0 : Option (Grid 12) := box27686_24_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1169_run0_eq : (box27686_24_gram1167_right.bind (run row27686Orientation.signs 12 0x71a881a771a5a17587a387317531a32171a5a37532717531)) = box27686_24_gram1169_run0 := by decide +kernel

private theorem box27686_24_gram1169_run : box27686_24_gram1167_right.bind (run row27686Orientation.signs 12 0x71a881a771a5a17587a387317531a32171a5a37532717531) = box27686_24_gram1169_run0 :=
  box27686_24_gram1169_run0_eq

def box27686_24_gram1169 : Tree 12 := .close 12 0x71a881a771a5a17587a387317531a32171a5a37532717531
private theorem box27686_24_gram1169_checked : box27686_24_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1167_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1169_run (by decide +kernel)

def box27686_24_gram1167 : Tree 12 := .split 7 0x84934351a05184a7507375a154a1 3 7 (102012884035909) box27686_24_gram1168 box27686_24_gram1169
private theorem box27686_24_gram1167_checked : box27686_24_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1165_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1167_run box27686_24_gram1167_left_eq box27686_24_gram1167_right_eq box27686_24_gram1168_checked box27686_24_gram1169_checked

def box27686_24_gram1165 : Tree 12 := .split 8 0x98308073507375a1a471a27187317031 1 10 (94769787918475) box27686_24_gram1166 box27686_24_gram1167
private theorem box27686_24_gram1165_checked : box27686_24_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1163_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1165_run box27686_24_gram1165_left_eq box27686_24_gram1165_right_eq box27686_24_gram1166_checked box27686_24_gram1167_checked

def box27686_24_gram1163 : Tree 12 := .split 13 0x213032108273213032102130321021303210a273823021303271 1 7 (-94769787918477) box27686_24_gram1164 box27686_24_gram1165
private theorem box27686_24_gram1163_checked : box27686_24_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1137_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1163_run box27686_24_gram1163_left_eq box27686_24_gram1163_right_eq box27686_24_gram1164_checked box27686_24_gram1165_checked

def box27686_24_gram1137 : Tree 12 := .split 1 0xa381 3 7 (90191445375991) box27686_24_gram1138 box27686_24_gram1163
private theorem box27686_24_gram1137_checked : box27686_24_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1123_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1137_run box27686_24_gram1137_left_eq box27686_24_gram1137_right_eq box27686_24_gram1138_checked box27686_24_gram1163_checked

def box27686_24_gram1123 : Tree 12 := .split 3 0x321021303210 1 10 (72042579107136) box27686_24_gram1124 box27686_24_gram1137
theorem box27686_24_gram1123_checked : box27686_24_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1122_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1123_run box27686_24_gram1123_left_eq box27686_24_gram1123_right_eq box27686_24_gram1124_checked box27686_24_gram1137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
