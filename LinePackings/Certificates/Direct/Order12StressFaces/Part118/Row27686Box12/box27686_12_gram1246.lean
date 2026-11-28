module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram1246_run : box27686_12_gram1182_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1182_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1182_right

private def box27686_12_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1182_right 0 0 1 7 (-86664511751657) false).map Grid.toRows)
private def box27686_12_gram1246_left : Option (Grid 12) := box27686_12_gram1246_leftRows.map Grid.ofRows
private theorem box27686_12_gram1246_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1182_right 0 0 1 7 (-86664511751657) false = box27686_12_gram1246_left := by decide +kernel

private def box27686_12_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1182_right 0 0 1 7 (-86664511751657) true).map Grid.toRows)
private def box27686_12_gram1246_right : Option (Grid 12) := box27686_12_gram1246_rightRows.map Grid.ofRows
private theorem box27686_12_gram1246_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1182_right 0 0 1 7 (-86664511751657) true = box27686_12_gram1246_right := by decide +kernel

private def box27686_12_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1246_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531))).map Grid.toRows)
private def box27686_12_gram1247_run0 : Option (Grid 12) := box27686_12_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1247_run0_eq : (box27686_12_gram1246_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531)) = box27686_12_gram1247_run0 := by decide +kernel

private theorem box27686_12_gram1247_run : box27686_12_gram1246_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531) = box27686_12_gram1247_run0 :=
  box27686_12_gram1247_run0_eq

def box27686_12_gram1247 : Tree 12 := .close 4 0x71a5a17571327531
private theorem box27686_12_gram1247_checked : box27686_12_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1246_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1247_run (by decide +kernel)

private theorem box27686_12_gram1248_run : box27686_12_gram1246_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1246_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1246_right

private def box27686_12_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1246_right 0 0 3 7 (158213729252115) false).map Grid.toRows)
private def box27686_12_gram1248_left : Option (Grid 12) := box27686_12_gram1248_leftRows.map Grid.ofRows
private theorem box27686_12_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1246_right 0 0 3 7 (158213729252115) false = box27686_12_gram1248_left := by decide +kernel

private def box27686_12_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1246_right 0 0 3 7 (158213729252115) true).map Grid.toRows)
private def box27686_12_gram1248_right : Option (Grid 12) := box27686_12_gram1248_rightRows.map Grid.ofRows
private theorem box27686_12_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1246_right 0 0 3 7 (158213729252115) true = box27686_12_gram1248_right := by decide +kernel

private theorem box27686_12_gram1249_run : box27686_12_gram1248_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1248_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1248_left

private def box27686_12_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1248_left 0 0 1 10 (159657939421676) false).map Grid.toRows)
private def box27686_12_gram1249_left : Option (Grid 12) := box27686_12_gram1249_leftRows.map Grid.ofRows
private theorem box27686_12_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1248_left 0 0 1 10 (159657939421676) false = box27686_12_gram1249_left := by decide +kernel

private def box27686_12_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1248_left 0 0 1 10 (159657939421676) true).map Grid.toRows)
private def box27686_12_gram1249_right : Option (Grid 12) := box27686_12_gram1249_rightRows.map Grid.ofRows
private theorem box27686_12_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1248_left 0 0 1 10 (159657939421676) true = box27686_12_gram1249_right := by decide +kernel

private theorem box27686_12_gram1250_run : box27686_12_gram1249_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1249_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1249_left

private def box27686_12_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1249_left 0 0 1 7 (-53364309918818) false).map Grid.toRows)
private def box27686_12_gram1250_left : Option (Grid 12) := box27686_12_gram1250_leftRows.map Grid.ofRows
private theorem box27686_12_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1249_left 0 0 1 7 (-53364309918818) false = box27686_12_gram1250_left := by decide +kernel

private def box27686_12_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1249_left 0 0 1 7 (-53364309918818) true).map Grid.toRows)
private def box27686_12_gram1250_right : Option (Grid 12) := box27686_12_gram1250_rightRows.map Grid.ofRows
private theorem box27686_12_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1249_left 0 0 1 7 (-53364309918818) true = box27686_12_gram1250_right := by decide +kernel

private def box27686_12_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1250_left.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531))).map Grid.toRows)
private def box27686_12_gram1251_run0 : Option (Grid 12) := box27686_12_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1251_run0_eq : (box27686_12_gram1250_left.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531)) = box27686_12_gram1251_run0 := by decide +kernel

private theorem box27686_12_gram1251_run : box27686_12_gram1250_left.bind (run row27686Orientation.signs 7 0xa751753171a575a1753171a57531) = box27686_12_gram1251_run0 :=
  box27686_12_gram1251_run0_eq

def box27686_12_gram1251 : Tree 12 := .close 7 0xa751753171a575a1753171a57531
private theorem box27686_12_gram1251_checked : box27686_12_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1250_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1251_run (by decide +kernel)

private theorem box27686_12_gram1252_run : box27686_12_gram1250_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1250_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1250_right

private def box27686_12_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1250_right 0 0 3 7 (134225985611385) false).map Grid.toRows)
private def box27686_12_gram1252_left : Option (Grid 12) := box27686_12_gram1252_leftRows.map Grid.ofRows
private theorem box27686_12_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1250_right 0 0 3 7 (134225985611385) false = box27686_12_gram1252_left := by decide +kernel

private def box27686_12_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1250_right 0 0 3 7 (134225985611385) true).map Grid.toRows)
private def box27686_12_gram1252_right : Option (Grid 12) := box27686_12_gram1252_rightRows.map Grid.ofRows
private theorem box27686_12_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1250_right 0 0 3 7 (134225985611385) true = box27686_12_gram1252_right := by decide +kernel

private def box27686_12_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1252_left.bind (run row27686Orientation.signs 4 0x3210213032a7a371))).map Grid.toRows)
private def box27686_12_gram1253_run0 : Option (Grid 12) := box27686_12_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1253_run0_eq : (box27686_12_gram1252_left.bind (run row27686Orientation.signs 4 0x3210213032a7a371)) = box27686_12_gram1253_run0 := by decide +kernel

private theorem box27686_12_gram1253_run : box27686_12_gram1252_left.bind (run row27686Orientation.signs 4 0x3210213032a7a371) = box27686_12_gram1253_run0 :=
  box27686_12_gram1253_run0_eq

private def box27686_12_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1253_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram1253_left : Option (Grid 12) := box27686_12_gram1253_leftRows.map Grid.ofRows
private theorem box27686_12_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1253_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1253_left := by decide +kernel

private def box27686_12_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1253_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram1253_right : Option (Grid 12) := box27686_12_gram1253_rightRows.map Grid.ofRows
private theorem box27686_12_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1253_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1253_right := by decide +kernel

private theorem box27686_12_gram1254_run : box27686_12_gram1253_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1253_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1253_left

private def box27686_12_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1253_left 0 0 1 7 (-36714209002398) false).map Grid.toRows)
private def box27686_12_gram1254_left : Option (Grid 12) := box27686_12_gram1254_leftRows.map Grid.ofRows
private theorem box27686_12_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1253_left 0 0 1 7 (-36714209002398) false = box27686_12_gram1254_left := by decide +kernel

private def box27686_12_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1253_left 0 0 1 7 (-36714209002398) true).map Grid.toRows)
private def box27686_12_gram1254_right : Option (Grid 12) := box27686_12_gram1254_rightRows.map Grid.ofRows
private theorem box27686_12_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1253_left 0 0 1 7 (-36714209002398) true = box27686_12_gram1254_right := by decide +kernel

private def box27686_12_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1254_left.bind (run row27686Orientation.signs 21 0x3210a0514051503121303210607254715371a27170515431213032a7a273507375a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1255_run0 : Option (Grid 12) := box27686_12_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1255_run0_eq : (box27686_12_gram1254_left.bind (run row27686Orientation.signs 21 0x3210a0514051503121303210607254715371a27170515431213032a7a273507375a1a471a37143717031)) = box27686_12_gram1255_run0 := by decide +kernel

private theorem box27686_12_gram1255_run : box27686_12_gram1254_left.bind (run row27686Orientation.signs 21 0x3210a0514051503121303210607254715371a27170515431213032a7a273507375a1a471a37143717031) = box27686_12_gram1255_run0 :=
  box27686_12_gram1255_run0_eq

private def box27686_12_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1255_run0 0 0 3 7 (122232113791020) false).map Grid.toRows)
private def box27686_12_gram1255_left : Option (Grid 12) := box27686_12_gram1255_leftRows.map Grid.ofRows
private theorem box27686_12_gram1255_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1255_run0 0 0 3 7 (122232113791020) false = box27686_12_gram1255_left := by decide +kernel

private def box27686_12_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1255_run0 0 0 3 7 (122232113791020) true).map Grid.toRows)
private def box27686_12_gram1255_right : Option (Grid 12) := box27686_12_gram1255_rightRows.map Grid.ofRows
private theorem box27686_12_gram1255_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1255_run0 0 0 3 7 (122232113791020) true = box27686_12_gram1255_right := by decide +kernel

private def box27686_12_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1255_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_12_gram1256_run0 : Option (Grid 12) := box27686_12_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1256_run0_eq : (box27686_12_gram1255_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_12_gram1256_run0 := by decide +kernel

private theorem box27686_12_gram1256_run : box27686_12_gram1255_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_12_gram1256_run0 :=
  box27686_12_gram1256_run0_eq

private def box27686_12_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1256_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1256_left : Option (Grid 12) := box27686_12_gram1256_leftRows.map Grid.ofRows
private theorem box27686_12_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1256_run0 0 0 1 10 (124759481587751) false = box27686_12_gram1256_left := by decide +kernel

private def box27686_12_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1256_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1256_right : Option (Grid 12) := box27686_12_gram1256_rightRows.map Grid.ofRows
private theorem box27686_12_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1256_run0 0 0 1 10 (124759481587751) true = box27686_12_gram1256_right := by decide +kernel

private def box27686_12_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1256_left.bind (run row27686Orientation.signs 32 0x409898b696758671762196b861a5a6218621984061a5a621615252a19571a27184a082a021309753a051954150318490327052738073914387a1547153717051403143a787a375a1a471a371a271))).map Grid.toRows)
private def box27686_12_gram1257_run0 : Option (Grid 12) := box27686_12_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1257_run0_eq : (box27686_12_gram1256_left.bind (run row27686Orientation.signs 32 0x409898b696758671762196b861a5a6218621984061a5a621615252a19571a27184a082a021309753a051954150318490327052738073914387a1547153717051403143a787a375a1a471a371a271)) = box27686_12_gram1257_run0 := by decide +kernel

private def box27686_12_gram1257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1257_run0.bind (run row27686Orientation.signs 7 0x409898b696758671762196b861a5))).map Grid.toRows)
private def box27686_12_gram1257_run32 : Option (Grid 12) := box27686_12_gram1257_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1257_run32_eq : (box27686_12_gram1257_run0.bind (run row27686Orientation.signs 7 0x409898b696758671762196b861a5)) = box27686_12_gram1257_run32 := by decide +kernel

private theorem box27686_12_gram1257_run : box27686_12_gram1256_left.bind (run row27686Orientation.signs 39 0x409898b696758671762196b861a5a6218621984061a5a621615252a19571a27184a082a021309753a051954150318490327052738073914387a1547153717051403143a787a375a1a471a371a271) = box27686_12_gram1257_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b696758671762196b861a5a6218621984061a5a621615252a19571a27184a082a021309753a051954150318490327052738073914387a1547153717051403143a787a375a1a471a371a271 box27686_12_gram1257_run0_eq (box27686_12_gram1257_run32_eq)

def box27686_12_gram1257 : Tree 12 := .close 39 0x409898b696758671762196b861a5a6218621984061a5a621615252a19571a27184a082a021309753a051954150318490327052738073914387a1547153717051403143a787a375a1a471a371a271
private theorem box27686_12_gram1257_checked : box27686_12_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1256_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1257_run (by decide +kernel)

private def box27686_12_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1256_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_12_gram1258_run0 : Option (Grid 12) := box27686_12_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1258_run0_eq : (box27686_12_gram1256_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_12_gram1258_run0 := by decide +kernel

private theorem box27686_12_gram1258_run : box27686_12_gram1256_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_12_gram1258_run0 :=
  box27686_12_gram1258_run0_eq

def box27686_12_gram1258 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_12_gram1258_checked : box27686_12_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1256_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1258_run (by decide +kernel)

def box27686_12_gram1256 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (124759481587751) box27686_12_gram1257 box27686_12_gram1258
private theorem box27686_12_gram1256_checked : box27686_12_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1255_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1256_run box27686_12_gram1256_left_eq box27686_12_gram1256_right_eq box27686_12_gram1257_checked box27686_12_gram1258_checked

private def box27686_12_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1255_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a0984021307620321043a7a0739753a37261529571a271527140519541543152315031602184a0849032708230213084a732a7a07380739143a372a371537143719731873175317031))).map Grid.toRows)
private def box27686_12_gram1259_run0 : Option (Grid 12) := box27686_12_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1259_run0_eq : (box27686_12_gram1255_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a0984021307620321043a7a0739753a37261529571a271527140519541543152315031602184a0849032708230213084a732a7a07380739143a372a371537143719731873175317031)) = box27686_12_gram1259_run0 := by decide +kernel

private def box27686_12_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1259_run0.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a09840213076203210))).map Grid.toRows)
private def box27686_12_gram1259_run32 : Option (Grid 12) := box27686_12_gram1259_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1259_run32_eq : (box27686_12_gram1259_run0.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a09840213076203210)) = box27686_12_gram1259_run32 := by decide +kernel

private def box27686_12_gram1259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1259_run32.bind (run row27686Orientation.signs 4 0x98b686a598a385a3))).map Grid.toRows)
private def box27686_12_gram1259_run64 : Option (Grid 12) := box27686_12_gram1259_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1259_run64_eq : (box27686_12_gram1259_run32.bind (run row27686Orientation.signs 4 0x98b686a598a385a3)) = box27686_12_gram1259_run64 := by decide +kernel

private theorem box27686_12_gram1259_run : box27686_12_gram1255_right.bind (run row27686Orientation.signs 68 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a0984021307620321043a7a0739753a37261529571a271527140519541543152315031602184a0849032708230213084a732a7a07380739143a372a371537143719731873175317031) = box27686_12_gram1259_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a0984021307620321043a7a0739753a37261529571a271527140519541543152315031602184a0849032708230213084a732a7a07380739143a372a371537143719731873175317031 box27686_12_gram1259_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a09840213076203210 box27686_12_gram1259_run32_eq (box27686_12_gram1259_run64_eq))

def box27686_12_gram1259 : Tree 12 := .close 68 0x98b686a598a385a3a9838573a382a372a27187618261a62182a0a94098402130321086b99675617587a3a073807387a2a372a271405195415431762184a082a0984021307620321043a7a0739753a37261529571a271527140519541543152315031602184a0849032708230213084a732a7a07380739143a372a371537143719731873175317031
private theorem box27686_12_gram1259_checked : box27686_12_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1255_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1259_run (by decide +kernel)

def box27686_12_gram1255 : Tree 12 := .split 21 0x3210a0514051503121303210607254715371a27170515431213032a7a273507375a1a471a37143717031 3 7 (122232113791020) box27686_12_gram1256 box27686_12_gram1259
private theorem box27686_12_gram1255_checked : box27686_12_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1254_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1255_run box27686_12_gram1255_left_eq box27686_12_gram1255_right_eq box27686_12_gram1256_checked box27686_12_gram1259_checked

private def box27686_12_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1254_right.bind (run row27686Orientation.signs 15 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_12_gram1260_run0 : Option (Grid 12) := box27686_12_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1260_run0_eq : (box27686_12_gram1254_right.bind (run row27686Orientation.signs 15 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_12_gram1260_run0 := by decide +kernel

private theorem box27686_12_gram1260_run : box27686_12_gram1254_right.bind (run row27686Orientation.signs 15 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a273a371) = box27686_12_gram1260_run0 :=
  box27686_12_gram1260_run0_eq

def box27686_12_gram1260 : Tree 12 := .close 15 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_12_gram1260_checked : box27686_12_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1254_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1260_run (by decide +kernel)

def box27686_12_gram1254 : Tree 12 := .split 0 0x0 1 7 (-36714209002398) box27686_12_gram1255 box27686_12_gram1260
private theorem box27686_12_gram1254_checked : box27686_12_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1253_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1254_run box27686_12_gram1254_left_eq box27686_12_gram1254_right_eq box27686_12_gram1255_checked box27686_12_gram1260_checked

private def box27686_12_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1253_right.bind (run row27686Orientation.signs 9 0x32a7a3515341213043a732a7a27354a1a351))).map Grid.toRows)
private def box27686_12_gram1261_run0 : Option (Grid 12) := box27686_12_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1261_run0_eq : (box27686_12_gram1253_right.bind (run row27686Orientation.signs 9 0x32a7a3515341213043a732a7a27354a1a351)) = box27686_12_gram1261_run0 := by decide +kernel

private theorem box27686_12_gram1261_run : box27686_12_gram1253_right.bind (run row27686Orientation.signs 9 0x32a7a3515341213043a732a7a27354a1a351) = box27686_12_gram1261_run0 :=
  box27686_12_gram1261_run0_eq

private def box27686_12_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1261_run0 0 0 1 7 (-36714209002398) false).map Grid.toRows)
private def box27686_12_gram1261_left : Option (Grid 12) := box27686_12_gram1261_leftRows.map Grid.ofRows
private theorem box27686_12_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1261_run0 0 0 1 7 (-36714209002398) false = box27686_12_gram1261_left := by decide +kernel

private def box27686_12_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1261_run0 0 0 1 7 (-36714209002398) true).map Grid.toRows)
private def box27686_12_gram1261_right : Option (Grid 12) := box27686_12_gram1261_rightRows.map Grid.ofRows
private theorem box27686_12_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1261_run0 0 0 1 7 (-36714209002398) true = box27686_12_gram1261_right := by decide +kernel

private def box27686_12_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1261_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_12_gram1262_run0 : Option (Grid 12) := box27686_12_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1262_run0_eq : (box27686_12_gram1261_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_12_gram1262_run0 := by decide +kernel

private theorem box27686_12_gram1262_run : box27686_12_gram1261_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_12_gram1262_run0 :=
  box27686_12_gram1262_run0_eq

def box27686_12_gram1262 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_12_gram1262_checked : box27686_12_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1261_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1262_run (by decide +kernel)

private def box27686_12_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1261_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_12_gram1263_run0 : Option (Grid 12) := box27686_12_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1263_run0_eq : (box27686_12_gram1261_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_12_gram1263_run0 := by decide +kernel

private theorem box27686_12_gram1263_run : box27686_12_gram1261_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_12_gram1263_run0 :=
  box27686_12_gram1263_run0_eq

def box27686_12_gram1263 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_12_gram1263_checked : box27686_12_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1261_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1263_run (by decide +kernel)

def box27686_12_gram1261 : Tree 12 := .split 9 0x32a7a3515341213043a732a7a27354a1a351 1 7 (-36714209002398) box27686_12_gram1262 box27686_12_gram1263
private theorem box27686_12_gram1261_checked : box27686_12_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1253_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1261_run box27686_12_gram1261_left_eq box27686_12_gram1261_right_eq box27686_12_gram1262_checked box27686_12_gram1263_checked

def box27686_12_gram1253 : Tree 12 := .split 4 0x3210213032a7a371 1 10 (136392300865726) box27686_12_gram1254 box27686_12_gram1261
private theorem box27686_12_gram1253_checked : box27686_12_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1252_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1253_run box27686_12_gram1253_left_eq box27686_12_gram1253_right_eq box27686_12_gram1254_checked box27686_12_gram1261_checked

private def box27686_12_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1252_right.bind (run row27686Orientation.signs 32 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371))).map Grid.toRows)
private def box27686_12_gram1264_run0 : Option (Grid 12) := box27686_12_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1264_run0_eq : (box27686_12_gram1252_right.bind (run row27686Orientation.signs 32 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371)) = box27686_12_gram1264_run0 := by decide +kernel

private def box27686_12_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1264_run0.bind (run row27686Orientation.signs 10 0xa372a2515231a3212130321032a7a32121303210))).map Grid.toRows)
private def box27686_12_gram1264_run32 : Option (Grid 12) := box27686_12_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1264_run32_eq : (box27686_12_gram1264_run0.bind (run row27686Orientation.signs 10 0xa372a2515231a3212130321032a7a32121303210)) = box27686_12_gram1264_run32 := by decide +kernel

private theorem box27686_12_gram1264_run : box27686_12_gram1252_right.bind (run row27686Orientation.signs 42 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371) = box27686_12_gram1264_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371 box27686_12_gram1264_run0_eq (box27686_12_gram1264_run32_eq)

def box27686_12_gram1264 : Tree 12 := .close 42 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a3212130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a27121303210a2732130321032a72173a371
private theorem box27686_12_gram1264_checked : box27686_12_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1252_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1264_run (by decide +kernel)

def box27686_12_gram1252 : Tree 12 := .split 0 0x0 3 7 (134225985611385) box27686_12_gram1253 box27686_12_gram1264
private theorem box27686_12_gram1252_checked : box27686_12_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1250_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1252_run box27686_12_gram1252_left_eq box27686_12_gram1252_right_eq box27686_12_gram1253_checked box27686_12_gram1264_checked

def box27686_12_gram1250 : Tree 12 := .split 0 0x0 1 7 (-53364309918818) box27686_12_gram1251 box27686_12_gram1252
private theorem box27686_12_gram1250_checked : box27686_12_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1249_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1250_run box27686_12_gram1250_left_eq box27686_12_gram1250_right_eq box27686_12_gram1251_checked box27686_12_gram1252_checked

private def box27686_12_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1249_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_12_gram1265_run0 : Option (Grid 12) := box27686_12_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1265_run0_eq : (box27686_12_gram1249_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_12_gram1265_run0 := by decide +kernel

private theorem box27686_12_gram1265_run : box27686_12_gram1249_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_12_gram1265_run0 :=
  box27686_12_gram1265_run0_eq

def box27686_12_gram1265 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_12_gram1265_checked : box27686_12_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1249_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1265_run (by decide +kernel)

def box27686_12_gram1249 : Tree 12 := .split 0 0x0 1 10 (159657939421676) box27686_12_gram1250 box27686_12_gram1265
private theorem box27686_12_gram1249_checked : box27686_12_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1248_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1249_run box27686_12_gram1249_left_eq box27686_12_gram1249_right_eq box27686_12_gram1250_checked box27686_12_gram1265_checked

private def box27686_12_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1248_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_12_gram1266_run0 : Option (Grid 12) := box27686_12_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1266_run0_eq : (box27686_12_gram1248_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_12_gram1266_run0 := by decide +kernel

private theorem box27686_12_gram1266_run : box27686_12_gram1248_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_12_gram1266_run0 :=
  box27686_12_gram1266_run0_eq

def box27686_12_gram1266 : Tree 12 := .close 1 0x7043
private theorem box27686_12_gram1266_checked : box27686_12_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1248_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1266_run (by decide +kernel)

def box27686_12_gram1248 : Tree 12 := .split 0 0x0 3 7 (158213729252115) box27686_12_gram1249 box27686_12_gram1266
private theorem box27686_12_gram1248_checked : box27686_12_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1246_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1248_run box27686_12_gram1248_left_eq box27686_12_gram1248_right_eq box27686_12_gram1249_checked box27686_12_gram1266_checked

def box27686_12_gram1246 : Tree 12 := .split 0 0x0 1 7 (-86664511751657) box27686_12_gram1247 box27686_12_gram1248
theorem box27686_12_gram1246_checked : box27686_12_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1182_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1246_run box27686_12_gram1246_left_eq box27686_12_gram1246_right_eq box27686_12_gram1247_checked box27686_12_gram1248_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
