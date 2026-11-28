module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram1134_run : box27686_10_gram1074_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1074_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1074_right

private def box27686_10_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1074_right 0 0 1 7 (-87447696931639) false).map Grid.toRows)
private def box27686_10_gram1134_left : Option (Grid 12) := box27686_10_gram1134_leftRows.map Grid.ofRows
private theorem box27686_10_gram1134_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1074_right 0 0 1 7 (-87447696931639) false = box27686_10_gram1134_left := by decide +kernel

private def box27686_10_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1074_right 0 0 1 7 (-87447696931639) true).map Grid.toRows)
private def box27686_10_gram1134_right : Option (Grid 12) := box27686_10_gram1134_rightRows.map Grid.ofRows
private theorem box27686_10_gram1134_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1074_right 0 0 1 7 (-87447696931639) true = box27686_10_gram1134_right := by decide +kernel

private def box27686_10_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1134_left.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_10_gram1135_run0 : Option (Grid 12) := box27686_10_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1135_run0_eq : (box27686_10_gram1134_left.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_10_gram1135_run0 := by decide +kernel

private theorem box27686_10_gram1135_run : box27686_10_gram1134_left.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_10_gram1135_run0 :=
  box27686_10_gram1135_run0_eq

def box27686_10_gram1135 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_10_gram1135_checked : box27686_10_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1134_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1135_run (by decide +kernel)

private theorem box27686_10_gram1136_run : box27686_10_gram1134_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1134_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1134_right

private def box27686_10_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1134_right 0 0 3 7 (157733072904028) false).map Grid.toRows)
private def box27686_10_gram1136_left : Option (Grid 12) := box27686_10_gram1136_leftRows.map Grid.ofRows
private theorem box27686_10_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1134_right 0 0 3 7 (157733072904028) false = box27686_10_gram1136_left := by decide +kernel

private def box27686_10_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1134_right 0 0 3 7 (157733072904028) true).map Grid.toRows)
private def box27686_10_gram1136_right : Option (Grid 12) := box27686_10_gram1136_rightRows.map Grid.ofRows
private theorem box27686_10_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1134_right 0 0 3 7 (157733072904028) true = box27686_10_gram1136_right := by decide +kernel

private theorem box27686_10_gram1137_run : box27686_10_gram1136_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1136_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1136_left

private def box27686_10_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1136_left 0 0 1 10 (159110724029403) false).map Grid.toRows)
private def box27686_10_gram1137_left : Option (Grid 12) := box27686_10_gram1137_leftRows.map Grid.ofRows
private theorem box27686_10_gram1137_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1136_left 0 0 1 10 (159110724029403) false = box27686_10_gram1137_left := by decide +kernel

private def box27686_10_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1136_left 0 0 1 10 (159110724029403) true).map Grid.toRows)
private def box27686_10_gram1137_right : Option (Grid 12) := box27686_10_gram1137_rightRows.map Grid.ofRows
private theorem box27686_10_gram1137_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1136_left 0 0 1 10 (159110724029403) true = box27686_10_gram1137_right := by decide +kernel

private theorem box27686_10_gram1138_run : box27686_10_gram1137_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1137_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1137_left

private def box27686_10_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1137_left 0 0 1 7 (-53215625584663) false).map Grid.toRows)
private def box27686_10_gram1138_left : Option (Grid 12) := box27686_10_gram1138_leftRows.map Grid.ofRows
private theorem box27686_10_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1137_left 0 0 1 7 (-53215625584663) false = box27686_10_gram1138_left := by decide +kernel

private def box27686_10_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1137_left 0 0 1 7 (-53215625584663) true).map Grid.toRows)
private def box27686_10_gram1138_right : Option (Grid 12) := box27686_10_gram1138_rightRows.map Grid.ofRows
private theorem box27686_10_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1137_left 0 0 1 7 (-53215625584663) true = box27686_10_gram1138_right := by decide +kernel

private def box27686_10_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1138_left.bind (run row27686Orientation.signs 7 0xa17575a1753171a5753171a57531))).map Grid.toRows)
private def box27686_10_gram1139_run0 : Option (Grid 12) := box27686_10_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1139_run0_eq : (box27686_10_gram1138_left.bind (run row27686Orientation.signs 7 0xa17575a1753171a5753171a57531)) = box27686_10_gram1139_run0 := by decide +kernel

private theorem box27686_10_gram1139_run : box27686_10_gram1138_left.bind (run row27686Orientation.signs 7 0xa17575a1753171a5753171a57531) = box27686_10_gram1139_run0 :=
  box27686_10_gram1139_run0_eq

def box27686_10_gram1139 : Tree 12 := .close 7 0xa17575a1753171a5753171a57531
private theorem box27686_10_gram1139_checked : box27686_10_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1138_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1139_run (by decide +kernel)

private theorem box27686_10_gram1140_run : box27686_10_gram1138_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1138_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1138_right

private def box27686_10_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1138_right 0 0 3 7 (133689719042721) false).map Grid.toRows)
private def box27686_10_gram1140_left : Option (Grid 12) := box27686_10_gram1140_leftRows.map Grid.ofRows
private theorem box27686_10_gram1140_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1138_right 0 0 3 7 (133689719042721) false = box27686_10_gram1140_left := by decide +kernel

private def box27686_10_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1138_right 0 0 3 7 (133689719042721) true).map Grid.toRows)
private def box27686_10_gram1140_right : Option (Grid 12) := box27686_10_gram1140_rightRows.map Grid.ofRows
private theorem box27686_10_gram1140_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1138_right 0 0 3 7 (133689719042721) true = box27686_10_gram1140_right := by decide +kernel

private def box27686_10_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1140_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371))).map Grid.toRows)
private def box27686_10_gram1141_run0 : Option (Grid 12) := box27686_10_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1141_run0_eq : (box27686_10_gram1140_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371)) = box27686_10_gram1141_run0 := by decide +kernel

private theorem box27686_10_gram1141_run : box27686_10_gram1140_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371) = box27686_10_gram1141_run0 :=
  box27686_10_gram1141_run0_eq

private def box27686_10_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1141_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram1141_left : Option (Grid 12) := box27686_10_gram1141_leftRows.map Grid.ofRows
private theorem box27686_10_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1141_run0 0 0 1 10 (135756195730783) false = box27686_10_gram1141_left := by decide +kernel

private def box27686_10_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1141_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram1141_right : Option (Grid 12) := box27686_10_gram1141_rightRows.map Grid.ofRows
private theorem box27686_10_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1141_run0 0 0 1 10 (135756195730783) true = box27686_10_gram1141_right := by decide +kernel

private theorem box27686_10_gram1142_run : box27686_10_gram1141_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1141_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1141_left

private def box27686_10_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1141_left 0 0 1 7 (-36099589911175) false).map Grid.toRows)
private def box27686_10_gram1142_left : Option (Grid 12) := box27686_10_gram1142_leftRows.map Grid.ofRows
private theorem box27686_10_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1141_left 0 0 1 7 (-36099589911175) false = box27686_10_gram1142_left := by decide +kernel

private def box27686_10_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1141_left 0 0 1 7 (-36099589911175) true).map Grid.toRows)
private def box27686_10_gram1142_right : Option (Grid 12) := box27686_10_gram1142_rightRows.map Grid.ofRows
private theorem box27686_10_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1141_left 0 0 1 7 (-36099589911175) true = box27686_10_gram1142_right := by decide +kernel

private def box27686_10_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1142_left.bind (run row27686Orientation.signs 8 0x327092307051a273507375a1a4717031))).map Grid.toRows)
private def box27686_10_gram1143_run0 : Option (Grid 12) := box27686_10_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1143_run0_eq : (box27686_10_gram1142_left.bind (run row27686Orientation.signs 8 0x327092307051a273507375a1a4717031)) = box27686_10_gram1143_run0 := by decide +kernel

private theorem box27686_10_gram1143_run : box27686_10_gram1142_left.bind (run row27686Orientation.signs 8 0x327092307051a273507375a1a4717031) = box27686_10_gram1143_run0 :=
  box27686_10_gram1143_run0_eq

private def box27686_10_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1143_run0 0 0 3 7 (121668042112067) false).map Grid.toRows)
private def box27686_10_gram1143_left : Option (Grid 12) := box27686_10_gram1143_leftRows.map Grid.ofRows
private theorem box27686_10_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1143_run0 0 0 3 7 (121668042112067) false = box27686_10_gram1143_left := by decide +kernel

private def box27686_10_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1143_run0 0 0 3 7 (121668042112067) true).map Grid.toRows)
private def box27686_10_gram1143_right : Option (Grid 12) := box27686_10_gram1143_rightRows.map Grid.ofRows
private theorem box27686_10_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1143_run0 0 0 3 7 (121668042112067) true = box27686_10_gram1143_right := by decide +kernel

private def box27686_10_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1143_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270))).map Grid.toRows)
private def box27686_10_gram1144_run0 : Option (Grid 12) := box27686_10_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1144_run0_eq : (box27686_10_gram1143_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270)) = box27686_10_gram1144_run0 := by decide +kernel

private theorem box27686_10_gram1144_run : box27686_10_gram1143_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270) = box27686_10_gram1144_run0 :=
  box27686_10_gram1144_run0_eq

private def box27686_10_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1144_run0 0 0 1 10 (124078931581473) false).map Grid.toRows)
private def box27686_10_gram1144_left : Option (Grid 12) := box27686_10_gram1144_leftRows.map Grid.ofRows
private theorem box27686_10_gram1144_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1144_run0 0 0 1 10 (124078931581473) false = box27686_10_gram1144_left := by decide +kernel

private def box27686_10_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1144_run0 0 0 1 10 (124078931581473) true).map Grid.toRows)
private def box27686_10_gram1144_right : Option (Grid 12) := box27686_10_gram1144_rightRows.map Grid.ofRows
private theorem box27686_10_gram1144_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1144_run0 0 0 1 10 (124078931581473) true = box27686_10_gram1144_right := by decide +kernel

private def box27686_10_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1144_left.bind (run row27686Orientation.signs 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051))).map Grid.toRows)
private def box27686_10_gram1145_run0 : Option (Grid 12) := box27686_10_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1145_run0_eq : (box27686_10_gram1144_left.bind (run row27686Orientation.signs 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051)) = box27686_10_gram1145_run0 := by decide +kernel

private theorem box27686_10_gram1145_run : box27686_10_gram1144_left.bind (run row27686Orientation.signs 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051) = box27686_10_gram1145_run0 :=
  box27686_10_gram1145_run0_eq

private def box27686_10_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1145_run0 0 0 1 7 (-44657607747919) false).map Grid.toRows)
private def box27686_10_gram1145_left : Option (Grid 12) := box27686_10_gram1145_leftRows.map Grid.ofRows
private theorem box27686_10_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1145_run0 0 0 1 7 (-44657607747919) false = box27686_10_gram1145_left := by decide +kernel

private def box27686_10_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1145_run0 0 0 1 7 (-44657607747919) true).map Grid.toRows)
private def box27686_10_gram1145_right : Option (Grid 12) := box27686_10_gram1145_rightRows.map Grid.ofRows
private theorem box27686_10_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1145_run0 0 0 1 7 (-44657607747919) true = box27686_10_gram1145_right := by decide +kernel

private def box27686_10_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1145_left.bind (run row27686Orientation.signs 32 0x826182a086b996b86175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a940213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031))).map Grid.toRows)
private def box27686_10_gram1146_run0 : Option (Grid 12) := box27686_10_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1146_run0_eq : (box27686_10_gram1145_left.bind (run row27686Orientation.signs 32 0x826182a086b996b86175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a940213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031)) = box27686_10_gram1146_run0 := by decide +kernel

private def box27686_10_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1146_run0.bind (run row27686Orientation.signs 19 0x826182a086b996b86175819398439143804376929672a07261527642a2715271427170519231))).map Grid.toRows)
private def box27686_10_gram1146_run32 : Option (Grid 12) := box27686_10_gram1146_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1146_run32_eq : (box27686_10_gram1146_run0.bind (run row27686Orientation.signs 19 0x826182a086b996b86175819398439143804376929672a07261527642a2715271427170519231)) = box27686_10_gram1146_run32 := by decide +kernel

private theorem box27686_10_gram1146_run : box27686_10_gram1145_left.bind (run row27686Orientation.signs 51 0x826182a086b996b86175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a940213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031) = box27686_10_gram1146_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826182a086b996b86175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a940213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031 box27686_10_gram1146_run0_eq (box27686_10_gram1146_run32_eq)

def box27686_10_gram1146 : Tree 12 := .close 51 0x826182a086b996b86175819398439143804376929672a07261527642a2715271427170519231862184a092a082a0a980a940213043a742a732a79783a073807397536453954391436472615287a175a1a4715471a371637153714371a2715271427175317031
private theorem box27686_10_gram1146_checked : box27686_10_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1145_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1146_run (by decide +kernel)

private def box27686_10_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1145_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271))).map Grid.toRows)
private def box27686_10_gram1147_run0 : Option (Grid 12) := box27686_10_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1147_run0_eq : (box27686_10_gram1145_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271)) = box27686_10_gram1147_run0 := by decide +kernel

private theorem box27686_10_gram1147_run : box27686_10_gram1145_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271) = box27686_10_gram1147_run0 :=
  box27686_10_gram1147_run0_eq

def box27686_10_gram1147 : Tree 12 := .close 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271
private theorem box27686_10_gram1147_checked : box27686_10_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1145_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1147_run (by decide +kernel)

def box27686_10_gram1145 : Tree 12 := .split 22 0x984084a08490213063203270807387a1705195415431403143a787a3a07375a154a142a1a471a371a271a051 1 7 (-44657607747919) box27686_10_gram1146 box27686_10_gram1147
private theorem box27686_10_gram1145_checked : box27686_10_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1144_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1145_run box27686_10_gram1145_left_eq box27686_10_gram1145_right_eq box27686_10_gram1146_checked box27686_10_gram1147_checked

private def box27686_10_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1144_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_10_gram1148_run0 : Option (Grid 12) := box27686_10_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1148_run0_eq : (box27686_10_gram1144_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_10_gram1148_run0 := by decide +kernel

private theorem box27686_10_gram1148_run : box27686_10_gram1144_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_10_gram1148_run0 :=
  box27686_10_gram1148_run0_eq

def box27686_10_gram1148 : Tree 12 := .close 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_10_gram1148_checked : box27686_10_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1144_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1148_run (by decide +kernel)

def box27686_10_gram1144 : Tree 12 := .split 5 0x213032a7a37170313270 1 10 (124078931581473) box27686_10_gram1145 box27686_10_gram1148
private theorem box27686_10_gram1144_checked : box27686_10_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1143_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1144_run box27686_10_gram1144_left_eq box27686_10_gram1144_right_eq box27686_10_gram1145_checked box27686_10_gram1148_checked

private def box27686_10_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1143_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753957195418621762182a098402130321061a5849380739753914387a2a62184a082a098406152a2715271a05140519541543152315031213084a782a732a780735471a3715371437187317031))).map Grid.toRows)
private def box27686_10_gram1149_run0 : Option (Grid 12) := box27686_10_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1149_run0_eq : (box27686_10_gram1143_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759753957195418621762182a098402130321061a5849380739753914387a2a62184a082a098406152a2715271a05140519541543152315031213084a782a732a780735471a3715371437187317031)) = box27686_10_gram1149_run0 := by decide +kernel

private def box27686_10_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1149_run0.bind (run row27686Orientation.signs 11 0x86b996b898b696759753957195418621762182a09840))).map Grid.toRows)
private def box27686_10_gram1149_run32 : Option (Grid 12) := box27686_10_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1149_run32_eq : (box27686_10_gram1149_run0.bind (run row27686Orientation.signs 11 0x86b996b898b696759753957195418621762182a09840)) = box27686_10_gram1149_run32 := by decide +kernel

private theorem box27686_10_gram1149_run : box27686_10_gram1143_right.bind (run row27686Orientation.signs 43 0x86b996b898b696759753957195418621762182a098402130321061a5849380739753914387a2a62184a082a098406152a2715271a05140519541543152315031213084a782a732a780735471a3715371437187317031) = box27686_10_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b696759753957195418621762182a098402130321061a5849380739753914387a2a62184a082a098406152a2715271a05140519541543152315031213084a782a732a780735471a3715371437187317031 box27686_10_gram1149_run0_eq (box27686_10_gram1149_run32_eq)

def box27686_10_gram1149 : Tree 12 := .close 43 0x86b996b898b696759753957195418621762182a098402130321061a5849380739753914387a2a62184a082a098406152a2715271a05140519541543152315031213084a782a732a780735471a3715371437187317031
private theorem box27686_10_gram1149_checked : box27686_10_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1143_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1149_run (by decide +kernel)

def box27686_10_gram1143 : Tree 12 := .split 8 0x327092307051a273507375a1a4717031 3 7 (121668042112067) box27686_10_gram1144 box27686_10_gram1149
private theorem box27686_10_gram1143_checked : box27686_10_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1142_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1143_run box27686_10_gram1143_left_eq box27686_10_gram1143_right_eq box27686_10_gram1144_checked box27686_10_gram1149_checked

private def box27686_10_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1142_right.bind (run row27686Orientation.signs 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_10_gram1150_run0 : Option (Grid 12) := box27686_10_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1150_run0_eq : (box27686_10_gram1142_right.bind (run row27686Orientation.signs 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_10_gram1150_run0 := by decide +kernel

private theorem box27686_10_gram1150_run : box27686_10_gram1142_right.bind (run row27686Orientation.signs 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_10_gram1150_run0 :=
  box27686_10_gram1150_run0_eq

def box27686_10_gram1150 : Tree 12 := .close 14 0x32a7a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_10_gram1150_checked : box27686_10_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1142_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1150_run (by decide +kernel)

def box27686_10_gram1142 : Tree 12 := .split 0 0x0 1 7 (-36099589911175) box27686_10_gram1143 box27686_10_gram1150
private theorem box27686_10_gram1142_checked : box27686_10_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1141_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1142_run box27686_10_gram1142_left_eq box27686_10_gram1142_right_eq box27686_10_gram1143_checked box27686_10_gram1150_checked

private def box27686_10_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1141_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351))).map Grid.toRows)
private def box27686_10_gram1151_run0 : Option (Grid 12) := box27686_10_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1151_run0_eq : (box27686_10_gram1141_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351)) = box27686_10_gram1151_run0 := by decide +kernel

private theorem box27686_10_gram1151_run : box27686_10_gram1141_right.bind (run row27686Orientation.signs 11 0x32a7a35153412130321043a7213032a7a27354a1a351) = box27686_10_gram1151_run0 :=
  box27686_10_gram1151_run0_eq

private def box27686_10_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1151_run0 0 0 1 7 (-36099589911175) false).map Grid.toRows)
private def box27686_10_gram1151_left : Option (Grid 12) := box27686_10_gram1151_leftRows.map Grid.ofRows
private theorem box27686_10_gram1151_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1151_run0 0 0 1 7 (-36099589911175) false = box27686_10_gram1151_left := by decide +kernel

private def box27686_10_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1151_run0 0 0 1 7 (-36099589911175) true).map Grid.toRows)
private def box27686_10_gram1151_right : Option (Grid 12) := box27686_10_gram1151_rightRows.map Grid.ofRows
private theorem box27686_10_gram1151_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1151_run0 0 0 1 7 (-36099589911175) true = box27686_10_gram1151_right := by decide +kernel

private def box27686_10_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1151_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_10_gram1152_run0 : Option (Grid 12) := box27686_10_gram1152_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1152_run0_eq : (box27686_10_gram1151_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_10_gram1152_run0 := by decide +kernel

private theorem box27686_10_gram1152_run : box27686_10_gram1151_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_10_gram1152_run0 :=
  box27686_10_gram1152_run0_eq

def box27686_10_gram1152 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_10_gram1152_checked : box27686_10_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1151_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1152_run (by decide +kernel)

private def box27686_10_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1151_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_10_gram1153_run0 : Option (Grid 12) := box27686_10_gram1153_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1153_run0_eq : (box27686_10_gram1151_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_10_gram1153_run0 := by decide +kernel

private theorem box27686_10_gram1153_run : box27686_10_gram1151_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_10_gram1153_run0 :=
  box27686_10_gram1153_run0_eq

def box27686_10_gram1153 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_10_gram1153_checked : box27686_10_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1151_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1153_run (by decide +kernel)

def box27686_10_gram1151 : Tree 12 := .split 11 0x32a7a35153412130321043a7213032a7a27354a1a351 1 7 (-36099589911175) box27686_10_gram1152 box27686_10_gram1153
private theorem box27686_10_gram1151_checked : box27686_10_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1141_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1151_run box27686_10_gram1151_left_eq box27686_10_gram1151_right_eq box27686_10_gram1152_checked box27686_10_gram1153_checked

def box27686_10_gram1141 : Tree 12 := .split 6 0x321021303210213032a7a371 1 10 (135756195730783) box27686_10_gram1142 box27686_10_gram1151
private theorem box27686_10_gram1141_checked : box27686_10_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1140_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1141_run box27686_10_gram1141_left_eq box27686_10_gram1141_right_eq box27686_10_gram1142_checked box27686_10_gram1151_checked

private def box27686_10_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1140_right.bind (run row27686Orientation.signs 32 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371))).map Grid.toRows)
private def box27686_10_gram1154_run0 : Option (Grid 12) := box27686_10_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1154_run0_eq : (box27686_10_gram1140_right.bind (run row27686Orientation.signs 32 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371)) = box27686_10_gram1154_run0 := by decide +kernel

private def box27686_10_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1154_run0.bind (run row27686Orientation.signs 22 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271))).map Grid.toRows)
private def box27686_10_gram1154_run32 : Option (Grid 12) := box27686_10_gram1154_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1154_run32_eq : (box27686_10_gram1154_run0.bind (run row27686Orientation.signs 22 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271)) = box27686_10_gram1154_run32 := by decide +kernel

private theorem box27686_10_gram1154_run : box27686_10_gram1140_right.bind (run row27686Orientation.signs 54 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371) = box27686_10_gram1154_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371 box27686_10_gram1154_run0_eq (box27686_10_gram1154_run32_eq)

def box27686_10_gram1154 : Tree 12 := .close 54 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371
private theorem box27686_10_gram1154_checked : box27686_10_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1140_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1154_run (by decide +kernel)

def box27686_10_gram1140 : Tree 12 := .split 0 0x0 3 7 (133689719042721) box27686_10_gram1141 box27686_10_gram1154
private theorem box27686_10_gram1140_checked : box27686_10_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1138_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1140_run box27686_10_gram1140_left_eq box27686_10_gram1140_right_eq box27686_10_gram1141_checked box27686_10_gram1154_checked

def box27686_10_gram1138 : Tree 12 := .split 0 0x0 1 7 (-53215625584663) box27686_10_gram1139 box27686_10_gram1140
private theorem box27686_10_gram1138_checked : box27686_10_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1137_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1138_run box27686_10_gram1138_left_eq box27686_10_gram1138_right_eq box27686_10_gram1139_checked box27686_10_gram1140_checked

private def box27686_10_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1137_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_10_gram1155_run0 : Option (Grid 12) := box27686_10_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1155_run0_eq : (box27686_10_gram1137_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_10_gram1155_run0 := by decide +kernel

private theorem box27686_10_gram1155_run : box27686_10_gram1137_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_10_gram1155_run0 :=
  box27686_10_gram1155_run0_eq

def box27686_10_gram1155 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_10_gram1155_checked : box27686_10_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1137_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1155_run (by decide +kernel)

def box27686_10_gram1137 : Tree 12 := .split 0 0x0 1 10 (159110724029403) box27686_10_gram1138 box27686_10_gram1155
private theorem box27686_10_gram1137_checked : box27686_10_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1136_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1137_run box27686_10_gram1137_left_eq box27686_10_gram1137_right_eq box27686_10_gram1138_checked box27686_10_gram1155_checked

private def box27686_10_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1136_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_10_gram1156_run0 : Option (Grid 12) := box27686_10_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1156_run0_eq : (box27686_10_gram1136_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_10_gram1156_run0 := by decide +kernel

private theorem box27686_10_gram1156_run : box27686_10_gram1136_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_10_gram1156_run0 :=
  box27686_10_gram1156_run0_eq

def box27686_10_gram1156 : Tree 12 := .close 1 0x7043
private theorem box27686_10_gram1156_checked : box27686_10_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1136_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1156_run (by decide +kernel)

def box27686_10_gram1136 : Tree 12 := .split 0 0x0 3 7 (157733072904028) box27686_10_gram1137 box27686_10_gram1156
private theorem box27686_10_gram1136_checked : box27686_10_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1134_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1136_run box27686_10_gram1136_left_eq box27686_10_gram1136_right_eq box27686_10_gram1137_checked box27686_10_gram1156_checked

def box27686_10_gram1134 : Tree 12 := .split 0 0x0 1 7 (-87447696931639) box27686_10_gram1135 box27686_10_gram1136
theorem box27686_10_gram1134_checked : box27686_10_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1074_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1134_run box27686_10_gram1134_left_eq box27686_10_gram1134_right_eq box27686_10_gram1135_checked box27686_10_gram1136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
