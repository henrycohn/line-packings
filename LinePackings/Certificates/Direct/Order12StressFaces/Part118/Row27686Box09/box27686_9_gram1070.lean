module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram1070_run : box27686_9_gram1014_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1014_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1014_right

private def box27686_9_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1014_right 0 0 1 7 (-87832223020672) false).map Grid.toRows)
private def box27686_9_gram1070_left : Option (Grid 12) := box27686_9_gram1070_leftRows.map Grid.ofRows
private theorem box27686_9_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1014_right 0 0 1 7 (-87832223020672) false = box27686_9_gram1070_left := by decide +kernel

private def box27686_9_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1014_right 0 0 1 7 (-87832223020672) true).map Grid.toRows)
private def box27686_9_gram1070_right : Option (Grid 12) := box27686_9_gram1070_rightRows.map Grid.ofRows
private theorem box27686_9_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1014_right 0 0 1 7 (-87832223020672) true = box27686_9_gram1070_right := by decide +kernel

private def box27686_9_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1070_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531))).map Grid.toRows)
private def box27686_9_gram1071_run0 : Option (Grid 12) := box27686_9_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1071_run0_eq : (box27686_9_gram1070_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531)) = box27686_9_gram1071_run0 := by decide +kernel

private theorem box27686_9_gram1071_run : box27686_9_gram1070_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531) = box27686_9_gram1071_run0 :=
  box27686_9_gram1071_run0_eq

def box27686_9_gram1071 : Tree 12 := .close 4 0x71a5a17571327531
private theorem box27686_9_gram1071_checked : box27686_9_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1070_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1071_run (by decide +kernel)

private theorem box27686_9_gram1072_run : box27686_9_gram1070_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1070_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1070_right

private def box27686_9_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1070_right 0 0 3 7 (157493143118943) false).map Grid.toRows)
private def box27686_9_gram1072_left : Option (Grid 12) := box27686_9_gram1072_leftRows.map Grid.ofRows
private theorem box27686_9_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1070_right 0 0 3 7 (157493143118943) false = box27686_9_gram1072_left := by decide +kernel

private def box27686_9_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1070_right 0 0 3 7 (157493143118943) true).map Grid.toRows)
private def box27686_9_gram1072_right : Option (Grid 12) := box27686_9_gram1072_rightRows.map Grid.ofRows
private theorem box27686_9_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1070_right 0 0 3 7 (157493143118943) true = box27686_9_gram1072_right := by decide +kernel

private theorem box27686_9_gram1073_run : box27686_9_gram1072_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1072_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1072_left

private def box27686_9_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1072_left 0 0 1 10 (158837298165003) false).map Grid.toRows)
private def box27686_9_gram1073_left : Option (Grid 12) := box27686_9_gram1073_leftRows.map Grid.ofRows
private theorem box27686_9_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1072_left 0 0 1 10 (158837298165003) false = box27686_9_gram1073_left := by decide +kernel

private def box27686_9_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1072_left 0 0 1 10 (158837298165003) true).map Grid.toRows)
private def box27686_9_gram1073_right : Option (Grid 12) := box27686_9_gram1073_rightRows.map Grid.ofRows
private theorem box27686_9_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1072_left 0 0 1 10 (158837298165003) true = box27686_9_gram1073_right := by decide +kernel

private theorem box27686_9_gram1074_run : box27686_9_gram1073_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1073_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1073_left

private def box27686_9_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1073_left 0 0 1 7 (-53138113830578) false).map Grid.toRows)
private def box27686_9_gram1074_left : Option (Grid 12) := box27686_9_gram1074_leftRows.map Grid.ofRows
private theorem box27686_9_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1073_left 0 0 1 7 (-53138113830578) false = box27686_9_gram1074_left := by decide +kernel

private def box27686_9_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1073_left 0 0 1 7 (-53138113830578) true).map Grid.toRows)
private def box27686_9_gram1074_right : Option (Grid 12) := box27686_9_gram1074_rightRows.map Grid.ofRows
private theorem box27686_9_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1073_left 0 0 1 7 (-53138113830578) true = box27686_9_gram1074_right := by decide +kernel

private def box27686_9_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1074_left.bind (run row27686Orientation.signs 8 0x753171a575a1753171a5753171a57531))).map Grid.toRows)
private def box27686_9_gram1075_run0 : Option (Grid 12) := box27686_9_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1075_run0_eq : (box27686_9_gram1074_left.bind (run row27686Orientation.signs 8 0x753171a575a1753171a5753171a57531)) = box27686_9_gram1075_run0 := by decide +kernel

private theorem box27686_9_gram1075_run : box27686_9_gram1074_left.bind (run row27686Orientation.signs 8 0x753171a575a1753171a5753171a57531) = box27686_9_gram1075_run0 :=
  box27686_9_gram1075_run0_eq

def box27686_9_gram1075 : Tree 12 := .close 8 0x753171a575a1753171a5753171a57531
private theorem box27686_9_gram1075_checked : box27686_9_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1074_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1075_run (by decide +kernel)

private theorem box27686_9_gram1076_run : box27686_9_gram1074_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1074_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1074_right

private def box27686_9_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1074_right 0 0 3 7 (133422183341826) false).map Grid.toRows)
private def box27686_9_gram1076_left : Option (Grid 12) := box27686_9_gram1076_leftRows.map Grid.ofRows
private theorem box27686_9_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1074_right 0 0 3 7 (133422183341826) false = box27686_9_gram1076_left := by decide +kernel

private def box27686_9_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1074_right 0 0 3 7 (133422183341826) true).map Grid.toRows)
private def box27686_9_gram1076_right : Option (Grid 12) := box27686_9_gram1076_rightRows.map Grid.ofRows
private theorem box27686_9_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1074_right 0 0 3 7 (133422183341826) true = box27686_9_gram1076_right := by decide +kernel

private theorem box27686_9_gram1077_run : box27686_9_gram1076_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1076_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1076_left

private def box27686_9_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1076_left 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram1077_left : Option (Grid 12) := box27686_9_gram1077_leftRows.map Grid.ofRows
private theorem box27686_9_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1076_left 0 0 1 10 (135438415910916) false = box27686_9_gram1077_left := by decide +kernel

private def box27686_9_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1076_left 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram1077_right : Option (Grid 12) := box27686_9_gram1077_rightRows.map Grid.ofRows
private theorem box27686_9_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1076_left 0 0 1 10 (135438415910916) true = box27686_9_gram1077_right := by decide +kernel

private theorem box27686_9_gram1078_run : box27686_9_gram1077_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1077_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1077_left

private def box27686_9_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1077_left 0 0 1 7 (-35791059235531) false).map Grid.toRows)
private def box27686_9_gram1078_left : Option (Grid 12) := box27686_9_gram1078_leftRows.map Grid.ofRows
private theorem box27686_9_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1077_left 0 0 1 7 (-35791059235531) false = box27686_9_gram1078_left := by decide +kernel

private def box27686_9_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1077_left 0 0 1 7 (-35791059235531) true).map Grid.toRows)
private def box27686_9_gram1078_right : Option (Grid 12) := box27686_9_gram1078_rightRows.map Grid.ofRows
private theorem box27686_9_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1077_left 0 0 1 7 (-35791059235531) true = box27686_9_gram1078_right := by decide +kernel

private def box27686_9_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1078_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031))).map Grid.toRows)
private def box27686_9_gram1079_run0 : Option (Grid 12) := box27686_9_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1079_run0_eq : (box27686_9_gram1078_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031)) = box27686_9_gram1079_run0 := by decide +kernel

private theorem box27686_9_gram1079_run : box27686_9_gram1078_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031) = box27686_9_gram1079_run0 :=
  box27686_9_gram1079_run0_eq

private def box27686_9_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1079_run0 0 0 3 7 (121386703453268) false).map Grid.toRows)
private def box27686_9_gram1079_left : Option (Grid 12) := box27686_9_gram1079_leftRows.map Grid.ofRows
private theorem box27686_9_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1079_run0 0 0 3 7 (121386703453268) false = box27686_9_gram1079_left := by decide +kernel

private def box27686_9_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1079_run0 0 0 3 7 (121386703453268) true).map Grid.toRows)
private def box27686_9_gram1079_right : Option (Grid 12) := box27686_9_gram1079_rightRows.map Grid.ofRows
private theorem box27686_9_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1079_run0 0 0 3 7 (121386703453268) true = box27686_9_gram1079_right := by decide +kernel

private def box27686_9_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1079_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_9_gram1080_run0 : Option (Grid 12) := box27686_9_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1080_run0_eq : (box27686_9_gram1079_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_9_gram1080_run0 := by decide +kernel

private theorem box27686_9_gram1080_run : box27686_9_gram1079_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_9_gram1080_run0 :=
  box27686_9_gram1080_run0_eq

private def box27686_9_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1080_run0 0 0 1 10 (123738974783873) false).map Grid.toRows)
private def box27686_9_gram1080_left : Option (Grid 12) := box27686_9_gram1080_leftRows.map Grid.ofRows
private theorem box27686_9_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1080_run0 0 0 1 10 (123738974783873) false = box27686_9_gram1080_left := by decide +kernel

private def box27686_9_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1080_run0 0 0 1 10 (123738974783873) true).map Grid.toRows)
private def box27686_9_gram1080_right : Option (Grid 12) := box27686_9_gram1080_rightRows.map Grid.ofRows
private theorem box27686_9_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1080_run0 0 0 1 10 (123738974783873) true = box27686_9_gram1080_right := by decide +kernel

private def box27686_9_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1080_left.bind (run row27686Orientation.signs 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051))).map Grid.toRows)
private def box27686_9_gram1081_run0 : Option (Grid 12) := box27686_9_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1081_run0_eq : (box27686_9_gram1080_left.bind (run row27686Orientation.signs 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051)) = box27686_9_gram1081_run0 := by decide +kernel

private theorem box27686_9_gram1081_run : box27686_9_gram1080_left.bind (run row27686Orientation.signs 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051) = box27686_9_gram1081_run0 :=
  box27686_9_gram1081_run0_eq

private def box27686_9_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1081_run0 0 0 1 7 (-44464586533055) false).map Grid.toRows)
private def box27686_9_gram1081_left : Option (Grid 12) := box27686_9_gram1081_leftRows.map Grid.ofRows
private theorem box27686_9_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1081_run0 0 0 1 7 (-44464586533055) false = box27686_9_gram1081_left := by decide +kernel

private def box27686_9_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1081_run0 0 0 1 7 (-44464586533055) true).map Grid.toRows)
private def box27686_9_gram1081_right : Option (Grid 12) := box27686_9_gram1081_rightRows.map Grid.ofRows
private theorem box27686_9_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1081_run0 0 0 1 7 (-44464586533055) true = box27686_9_gram1081_right := by decide +kernel

private def box27686_9_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1081_left.bind (run row27686Orientation.signs 32 0x826182a086b996b821a76175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a9408230213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031))).map Grid.toRows)
private def box27686_9_gram1082_run0 : Option (Grid 12) := box27686_9_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1082_run0_eq : (box27686_9_gram1081_left.bind (run row27686Orientation.signs 32 0x826182a086b996b821a76175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a9408230213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031)) = box27686_9_gram1082_run0 := by decide +kernel

private def box27686_9_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1082_run0.bind (run row27686Orientation.signs 21 0x826182a086b996b821a76175819398439143804376929672a07261527642a27152714271705192318621))).map Grid.toRows)
private def box27686_9_gram1082_run32 : Option (Grid 12) := box27686_9_gram1082_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1082_run32_eq : (box27686_9_gram1082_run0.bind (run row27686Orientation.signs 21 0x826182a086b996b821a76175819398439143804376929672a07261527642a27152714271705192318621)) = box27686_9_gram1082_run32 := by decide +kernel

private theorem box27686_9_gram1082_run : box27686_9_gram1081_left.bind (run row27686Orientation.signs 53 0x826182a086b996b821a76175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a9408230213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031) = box27686_9_gram1082_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x826182a086b996b821a76175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a9408230213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031 box27686_9_gram1082_run0_eq (box27686_9_gram1082_run32_eq)

def box27686_9_gram1082 : Tree 12 := .close 53 0x826182a086b996b821a76175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a9408230213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031
private theorem box27686_9_gram1082_checked : box27686_9_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1081_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1082_run (by decide +kernel)

private def box27686_9_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1081_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271))).map Grid.toRows)
private def box27686_9_gram1083_run0 : Option (Grid 12) := box27686_9_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1083_run0_eq : (box27686_9_gram1081_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271)) = box27686_9_gram1083_run0 := by decide +kernel

private theorem box27686_9_gram1083_run : box27686_9_gram1081_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271) = box27686_9_gram1083_run0 :=
  box27686_9_gram1083_run0_eq

def box27686_9_gram1083 : Tree 12 := .close 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271
private theorem box27686_9_gram1083_checked : box27686_9_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1081_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1083_run (by decide +kernel)

def box27686_9_gram1081 : Tree 12 := .split 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051 1 7 (-44464586533055) box27686_9_gram1082 box27686_9_gram1083
private theorem box27686_9_gram1081_checked : box27686_9_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1080_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1081_run box27686_9_gram1081_left_eq box27686_9_gram1081_right_eq box27686_9_gram1082_checked box27686_9_gram1083_checked

private def box27686_9_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1080_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_9_gram1084_run0 : Option (Grid 12) := box27686_9_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1084_run0_eq : (box27686_9_gram1080_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_9_gram1084_run0 := by decide +kernel

private theorem box27686_9_gram1084_run : box27686_9_gram1080_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_9_gram1084_run0 :=
  box27686_9_gram1084_run0_eq

def box27686_9_gram1084 : Tree 12 := .close 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_9_gram1084_checked : box27686_9_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1080_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1084_run (by decide +kernel)

def box27686_9_gram1080 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (123738974783873) box27686_9_gram1081 box27686_9_gram1084
private theorem box27686_9_gram1080_checked : box27686_9_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1079_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1080_run box27686_9_gram1080_left_eq box27686_9_gram1080_right_eq box27686_9_gram1081_checked box27686_9_gram1084_checked

private def box27686_9_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1079_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753957195418621762182a098402130321061a584938073914387a2a62184a082a098406152a2715271a0514051543152315031213084a782a732a780735471a37153714371873175317031))).map Grid.toRows)
private def box27686_9_gram1085_run0 : Option (Grid 12) := box27686_9_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1085_run0_eq : (box27686_9_gram1079_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753957195418621762182a098402130321061a584938073914387a2a62184a082a098406152a2715271a0514051543152315031213084a782a732a780735471a37153714371873175317031)) = box27686_9_gram1085_run0 := by decide +kernel

private def box27686_9_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1085_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696759753957195418621762182a0))).map Grid.toRows)
private def box27686_9_gram1085_run32 : Option (Grid 12) := box27686_9_gram1085_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1085_run32_eq : (box27686_9_gram1085_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696759753957195418621762182a0)) = box27686_9_gram1085_run32 := by decide +kernel

private theorem box27686_9_gram1085_run : box27686_9_gram1079_right.bind (run row27686Orientation.signs 42 0x86b996b898b696759753957195418621762182a098402130321061a584938073914387a2a62184a082a098406152a2715271a0514051543152315031213084a782a732a780735471a37153714371873175317031) = box27686_9_gram1085_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696759753957195418621762182a098402130321061a584938073914387a2a62184a082a098406152a2715271a0514051543152315031213084a782a732a780735471a37153714371873175317031 box27686_9_gram1085_run0_eq (box27686_9_gram1085_run32_eq)

def box27686_9_gram1085 : Tree 12 := .close 42 0x86b996b898b696759753957195418621762182a098402130321061a584938073914387a2a62184a082a098406152a2715271a0514051543152315031213084a782a732a780735471a37153714371873175317031
private theorem box27686_9_gram1085_checked : box27686_9_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1079_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1085_run (by decide +kernel)

def box27686_9_gram1079 : Tree 12 := .split 9 0x327092307051a273507375a1a471a3717031 3 7 (121386703453268) box27686_9_gram1080 box27686_9_gram1085
private theorem box27686_9_gram1079_checked : box27686_9_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1078_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1079_run box27686_9_gram1079_left_eq box27686_9_gram1079_right_eq box27686_9_gram1080_checked box27686_9_gram1085_checked

private def box27686_9_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1078_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_9_gram1086_run0 : Option (Grid 12) := box27686_9_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1086_run0_eq : (box27686_9_gram1078_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_9_gram1086_run0 := by decide +kernel

private theorem box27686_9_gram1086_run : box27686_9_gram1078_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_9_gram1086_run0 :=
  box27686_9_gram1086_run0_eq

def box27686_9_gram1086 : Tree 12 := .close 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_9_gram1086_checked : box27686_9_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1078_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1086_run (by decide +kernel)

def box27686_9_gram1078 : Tree 12 := .split 0 0x0 1 7 (-35791059235531) box27686_9_gram1079 box27686_9_gram1086
private theorem box27686_9_gram1078_checked : box27686_9_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1077_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1078_run box27686_9_gram1078_left_eq box27686_9_gram1078_right_eq box27686_9_gram1079_checked box27686_9_gram1086_checked

private def box27686_9_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1077_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351))).map Grid.toRows)
private def box27686_9_gram1087_run0 : Option (Grid 12) := box27686_9_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1087_run0_eq : (box27686_9_gram1077_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351)) = box27686_9_gram1087_run0 := by decide +kernel

private theorem box27686_9_gram1087_run : box27686_9_gram1077_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351) = box27686_9_gram1087_run0 :=
  box27686_9_gram1087_run0_eq

private def box27686_9_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1087_run0 0 0 1 7 (-35791059235531) false).map Grid.toRows)
private def box27686_9_gram1087_left : Option (Grid 12) := box27686_9_gram1087_leftRows.map Grid.ofRows
private theorem box27686_9_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1087_run0 0 0 1 7 (-35791059235531) false = box27686_9_gram1087_left := by decide +kernel

private def box27686_9_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1087_run0 0 0 1 7 (-35791059235531) true).map Grid.toRows)
private def box27686_9_gram1087_right : Option (Grid 12) := box27686_9_gram1087_rightRows.map Grid.ofRows
private theorem box27686_9_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1087_run0 0 0 1 7 (-35791059235531) true = box27686_9_gram1087_right := by decide +kernel

private def box27686_9_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1087_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_9_gram1088_run0 : Option (Grid 12) := box27686_9_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1088_run0_eq : (box27686_9_gram1087_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_9_gram1088_run0 := by decide +kernel

private theorem box27686_9_gram1088_run : box27686_9_gram1087_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_9_gram1088_run0 :=
  box27686_9_gram1088_run0_eq

def box27686_9_gram1088 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_9_gram1088_checked : box27686_9_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1087_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1088_run (by decide +kernel)

private def box27686_9_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1087_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_9_gram1089_run0 : Option (Grid 12) := box27686_9_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1089_run0_eq : (box27686_9_gram1087_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_9_gram1089_run0 := by decide +kernel

private theorem box27686_9_gram1089_run : box27686_9_gram1087_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_9_gram1089_run0 :=
  box27686_9_gram1089_run0_eq

def box27686_9_gram1089 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_9_gram1089_checked : box27686_9_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1087_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1089_run (by decide +kernel)

def box27686_9_gram1087 : Tree 12 := .split 11 0x32a7a35153412130321043a7213032a7a27354a1a351 1 7 (-35791059235531) box27686_9_gram1088 box27686_9_gram1089
private theorem box27686_9_gram1087_checked : box27686_9_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1077_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1087_run box27686_9_gram1087_left_eq box27686_9_gram1087_right_eq box27686_9_gram1088_checked box27686_9_gram1089_checked

def box27686_9_gram1077 : Tree 12 := .split 0 0x0 1 10 (135438415910916) box27686_9_gram1078 box27686_9_gram1087
private theorem box27686_9_gram1077_checked : box27686_9_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1076_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1077_run box27686_9_gram1077_left_eq box27686_9_gram1077_right_eq box27686_9_gram1078_checked box27686_9_gram1087_checked

private def box27686_9_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1076_right.bind (run row27686Orientation.signs 32 0x32a7a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a371))).map Grid.toRows)
private def box27686_9_gram1090_run0 : Option (Grid 12) := box27686_9_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1090_run0_eq : (box27686_9_gram1076_right.bind (run row27686Orientation.signs 32 0x32a7a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a371)) = box27686_9_gram1090_run0 := by decide +kernel

private def box27686_9_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1090_run0.bind (run row27686Orientation.signs 18 0x32a7a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a321))).map Grid.toRows)
private def box27686_9_gram1090_run32 : Option (Grid 12) := box27686_9_gram1090_run32Rows.map Grid.ofRows
private theorem box27686_9_gram1090_run32_eq : (box27686_9_gram1090_run0.bind (run row27686Orientation.signs 18 0x32a7a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a321)) = box27686_9_gram1090_run32 := by decide +kernel

private theorem box27686_9_gram1090_run : box27686_9_gram1076_right.bind (run row27686Orientation.signs 50 0x32a7a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a371) = box27686_9_gram1090_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x32a7a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a371 box27686_9_gram1090_run0_eq (box27686_9_gram1090_run32_eq)

private def box27686_9_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1090_run32 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram1090_left : Option (Grid 12) := box27686_9_gram1090_leftRows.map Grid.ofRows
private theorem box27686_9_gram1090_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1090_run32 0 0 1 10 (135438415910916) false = box27686_9_gram1090_left := by decide +kernel

private def box27686_9_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1090_run32 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram1090_right : Option (Grid 12) := box27686_9_gram1090_rightRows.map Grid.ofRows
private theorem box27686_9_gram1090_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1090_run32 0 0 1 10 (135438415910916) true = box27686_9_gram1090_right := by decide +kernel

private def box27686_9_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1090_left.bind (run row27686Orientation.signs 7 0x10a3a372a271a251523121303210))).map Grid.toRows)
private def box27686_9_gram1091_run0 : Option (Grid 12) := box27686_9_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1091_run0_eq : (box27686_9_gram1090_left.bind (run row27686Orientation.signs 7 0x10a3a372a271a251523121303210)) = box27686_9_gram1091_run0 := by decide +kernel

private theorem box27686_9_gram1091_run : box27686_9_gram1090_left.bind (run row27686Orientation.signs 7 0x10a3a372a271a251523121303210) = box27686_9_gram1091_run0 :=
  box27686_9_gram1091_run0_eq

def box27686_9_gram1091 : Tree 12 := .close 7 0x10a3a372a271a251523121303210
private theorem box27686_9_gram1091_checked : box27686_9_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1090_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1091_run (by decide +kernel)

private def box27686_9_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1090_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_9_gram1092_run0 : Option (Grid 12) := box27686_9_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1092_run0_eq : (box27686_9_gram1090_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_9_gram1092_run0 := by decide +kernel

private theorem box27686_9_gram1092_run : box27686_9_gram1090_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_9_gram1092_run0 :=
  box27686_9_gram1092_run0_eq

def box27686_9_gram1092 : Tree 12 := .close 1 0xa031
private theorem box27686_9_gram1092_checked : box27686_9_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1090_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1092_run (by decide +kernel)

def box27686_9_gram1090 : Tree 12 := .split 50 0x32a7a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a3212130321032a7a271a3212130321032a7a32121303210a27121303210a273213032a7a371 1 10 (135438415910916) box27686_9_gram1091 box27686_9_gram1092
private theorem box27686_9_gram1090_checked : box27686_9_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1076_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1090_run box27686_9_gram1090_left_eq box27686_9_gram1090_right_eq box27686_9_gram1091_checked box27686_9_gram1092_checked

def box27686_9_gram1076 : Tree 12 := .split 0 0x0 3 7 (133422183341826) box27686_9_gram1077 box27686_9_gram1090
private theorem box27686_9_gram1076_checked : box27686_9_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1074_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1076_run box27686_9_gram1076_left_eq box27686_9_gram1076_right_eq box27686_9_gram1077_checked box27686_9_gram1090_checked

def box27686_9_gram1074 : Tree 12 := .split 0 0x0 1 7 (-53138113830578) box27686_9_gram1075 box27686_9_gram1076
private theorem box27686_9_gram1074_checked : box27686_9_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1073_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1074_run box27686_9_gram1074_left_eq box27686_9_gram1074_right_eq box27686_9_gram1075_checked box27686_9_gram1076_checked

private def box27686_9_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1073_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_9_gram1093_run0 : Option (Grid 12) := box27686_9_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1093_run0_eq : (box27686_9_gram1073_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_9_gram1093_run0 := by decide +kernel

private theorem box27686_9_gram1093_run : box27686_9_gram1073_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_9_gram1093_run0 :=
  box27686_9_gram1093_run0_eq

def box27686_9_gram1093 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_9_gram1093_checked : box27686_9_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1073_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1093_run (by decide +kernel)

def box27686_9_gram1073 : Tree 12 := .split 0 0x0 1 10 (158837298165003) box27686_9_gram1074 box27686_9_gram1093
private theorem box27686_9_gram1073_checked : box27686_9_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1072_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1073_run box27686_9_gram1073_left_eq box27686_9_gram1073_right_eq box27686_9_gram1074_checked box27686_9_gram1093_checked

private def box27686_9_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1072_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_9_gram1094_run0 : Option (Grid 12) := box27686_9_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_9_gram1094_run0_eq : (box27686_9_gram1072_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_9_gram1094_run0 := by decide +kernel

private theorem box27686_9_gram1094_run : box27686_9_gram1072_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_9_gram1094_run0 :=
  box27686_9_gram1094_run0_eq

def box27686_9_gram1094 : Tree 12 := .close 1 0x7043
private theorem box27686_9_gram1094_checked : box27686_9_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1072_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram1094_run (by decide +kernel)

def box27686_9_gram1072 : Tree 12 := .split 0 0x0 3 7 (157493143118943) box27686_9_gram1073 box27686_9_gram1094
private theorem box27686_9_gram1072_checked : box27686_9_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1070_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1072_run box27686_9_gram1072_left_eq box27686_9_gram1072_right_eq box27686_9_gram1073_checked box27686_9_gram1094_checked

def box27686_9_gram1070 : Tree 12 := .split 0 0x0 1 7 (-87832223020672) box27686_9_gram1071 box27686_9_gram1072
theorem box27686_9_gram1070_checked : box27686_9_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram1014_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram1070_run box27686_9_gram1070_left_eq box27686_9_gram1070_right_eq box27686_9_gram1071_checked box27686_9_gram1072_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
