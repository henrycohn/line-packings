module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram1288_run : box27686_13_gram1224_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1224_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1224_right

private def box27686_13_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1224_right 0 0 1 7 (-86265694721959) false).map Grid.toRows)
private def box27686_13_gram1288_left : Option (Grid 12) := box27686_13_gram1288_leftRows.map Grid.ofRows
private theorem box27686_13_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1224_right 0 0 1 7 (-86265694721959) false = box27686_13_gram1288_left := by decide +kernel

private def box27686_13_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1224_right 0 0 1 7 (-86265694721959) true).map Grid.toRows)
private def box27686_13_gram1288_right : Option (Grid 12) := box27686_13_gram1288_rightRows.map Grid.ofRows
private theorem box27686_13_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1224_right 0 0 1 7 (-86265694721959) true = box27686_13_gram1288_right := by decide +kernel

private def box27686_13_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1288_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531))).map Grid.toRows)
private def box27686_13_gram1289_run0 : Option (Grid 12) := box27686_13_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1289_run0_eq : (box27686_13_gram1288_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531)) = box27686_13_gram1289_run0 := by decide +kernel

private theorem box27686_13_gram1289_run : box27686_13_gram1288_left.bind (run row27686Orientation.signs 4 0x71a5a17571327531) = box27686_13_gram1289_run0 :=
  box27686_13_gram1289_run0_eq

def box27686_13_gram1289 : Tree 12 := .close 4 0x71a5a17571327531
private theorem box27686_13_gram1289_checked : box27686_13_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1288_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1289_run (by decide +kernel)

private theorem box27686_13_gram1290_run : box27686_13_gram1288_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1288_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1288_right

private def box27686_13_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1288_right 0 0 3 7 (158454456292323) false).map Grid.toRows)
private def box27686_13_gram1290_left : Option (Grid 12) := box27686_13_gram1290_leftRows.map Grid.ofRows
private theorem box27686_13_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1288_right 0 0 3 7 (158454456292323) false = box27686_13_gram1290_left := by decide +kernel

private def box27686_13_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1288_right 0 0 3 7 (158454456292323) true).map Grid.toRows)
private def box27686_13_gram1290_right : Option (Grid 12) := box27686_13_gram1290_rightRows.map Grid.ofRows
private theorem box27686_13_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1288_right 0 0 3 7 (158454456292323) true = box27686_13_gram1290_right := by decide +kernel

private theorem box27686_13_gram1291_run : box27686_13_gram1290_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1290_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1290_left

private def box27686_13_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1290_left 0 0 1 10 (159931728949547) false).map Grid.toRows)
private def box27686_13_gram1291_left : Option (Grid 12) := box27686_13_gram1291_leftRows.map Grid.ofRows
private theorem box27686_13_gram1291_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1290_left 0 0 1 10 (159931728949547) false = box27686_13_gram1291_left := by decide +kernel

private def box27686_13_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1290_left 0 0 1 10 (159931728949547) true).map Grid.toRows)
private def box27686_13_gram1291_right : Option (Grid 12) := box27686_13_gram1291_rightRows.map Grid.ofRows
private theorem box27686_13_gram1291_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1290_left 0 0 1 10 (159931728949547) true = box27686_13_gram1291_right := by decide +kernel

private theorem box27686_13_gram1292_run : box27686_13_gram1291_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1291_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1291_left

private def box27686_13_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1291_left 0 0 1 7 (-53435403529511) false).map Grid.toRows)
private def box27686_13_gram1292_left : Option (Grid 12) := box27686_13_gram1292_leftRows.map Grid.ofRows
private theorem box27686_13_gram1292_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1291_left 0 0 1 7 (-53435403529511) false = box27686_13_gram1292_left := by decide +kernel

private def box27686_13_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1291_left 0 0 1 7 (-53435403529511) true).map Grid.toRows)
private def box27686_13_gram1292_right : Option (Grid 12) := box27686_13_gram1292_rightRows.map Grid.ofRows
private theorem box27686_13_gram1292_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1291_left 0 0 1 7 (-53435403529511) true = box27686_13_gram1292_right := by decide +kernel

private def box27686_13_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1292_left.bind (run row27686Orientation.signs 6 0x753171a575a1753171a57531))).map Grid.toRows)
private def box27686_13_gram1293_run0 : Option (Grid 12) := box27686_13_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1293_run0_eq : (box27686_13_gram1292_left.bind (run row27686Orientation.signs 6 0x753171a575a1753171a57531)) = box27686_13_gram1293_run0 := by decide +kernel

private theorem box27686_13_gram1293_run : box27686_13_gram1292_left.bind (run row27686Orientation.signs 6 0x753171a575a1753171a57531) = box27686_13_gram1293_run0 :=
  box27686_13_gram1293_run0_eq

def box27686_13_gram1293 : Tree 12 := .close 6 0x753171a575a1753171a57531
private theorem box27686_13_gram1293_checked : box27686_13_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1292_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1293_run (by decide +kernel)

private theorem box27686_13_gram1294_run : box27686_13_gram1292_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1292_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1292_right

private def box27686_13_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1292_right 0 0 3 7 (134494717194963) false).map Grid.toRows)
private def box27686_13_gram1294_left : Option (Grid 12) := box27686_13_gram1294_leftRows.map Grid.ofRows
private theorem box27686_13_gram1294_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1292_right 0 0 3 7 (134494717194963) false = box27686_13_gram1294_left := by decide +kernel

private def box27686_13_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1292_right 0 0 3 7 (134494717194963) true).map Grid.toRows)
private def box27686_13_gram1294_right : Option (Grid 12) := box27686_13_gram1294_rightRows.map Grid.ofRows
private theorem box27686_13_gram1294_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1292_right 0 0 3 7 (134494717194963) true = box27686_13_gram1294_right := by decide +kernel

private def box27686_13_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1294_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371))).map Grid.toRows)
private def box27686_13_gram1295_run0 : Option (Grid 12) := box27686_13_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1295_run0_eq : (box27686_13_gram1294_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371)) = box27686_13_gram1295_run0 := by decide +kernel

private theorem box27686_13_gram1295_run : box27686_13_gram1294_left.bind (run row27686Orientation.signs 5 0x3210a273213032a7a371) = box27686_13_gram1295_run0 :=
  box27686_13_gram1295_run0_eq

private def box27686_13_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1295_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram1295_left : Option (Grid 12) := box27686_13_gram1295_leftRows.map Grid.ofRows
private theorem box27686_13_gram1295_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1295_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1295_left := by decide +kernel

private def box27686_13_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1295_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram1295_right : Option (Grid 12) := box27686_13_gram1295_rightRows.map Grid.ofRows
private theorem box27686_13_gram1295_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1295_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1295_right := by decide +kernel

private def box27686_13_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1295_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_13_gram1296_run0 : Option (Grid 12) := box27686_13_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1296_run0_eq : (box27686_13_gram1295_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_13_gram1296_run0 := by decide +kernel

private theorem box27686_13_gram1296_run : box27686_13_gram1295_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_13_gram1296_run0 :=
  box27686_13_gram1296_run0_eq

private def box27686_13_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1296_run0 0 0 1 7 (-37020257933287) false).map Grid.toRows)
private def box27686_13_gram1296_left : Option (Grid 12) := box27686_13_gram1296_leftRows.map Grid.ofRows
private theorem box27686_13_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1296_run0 0 0 1 7 (-37020257933287) false = box27686_13_gram1296_left := by decide +kernel

private def box27686_13_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1296_run0 0 0 1 7 (-37020257933287) true).map Grid.toRows)
private def box27686_13_gram1296_right : Option (Grid 12) := box27686_13_gram1296_rightRows.map Grid.ofRows
private theorem box27686_13_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1296_run0 0 0 1 7 (-37020257933287) true = box27686_13_gram1296_right := by decide +kernel

private def box27686_13_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1296_left.bind (run row27686Orientation.signs 21 0x3210a27121303210213032104351a05140515031213054715371705132a7504375a1a4715471a3714371))).map Grid.toRows)
private def box27686_13_gram1297_run0 : Option (Grid 12) := box27686_13_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1297_run0_eq : (box27686_13_gram1296_left.bind (run row27686Orientation.signs 21 0x3210a27121303210213032104351a05140515031213054715371705132a7504375a1a4715471a3714371)) = box27686_13_gram1297_run0 := by decide +kernel

private theorem box27686_13_gram1297_run : box27686_13_gram1296_left.bind (run row27686Orientation.signs 21 0x3210a27121303210213032104351a05140515031213054715371705132a7504375a1a4715471a3714371) = box27686_13_gram1297_run0 :=
  box27686_13_gram1297_run0_eq

private def box27686_13_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1297_run0 0 0 3 7 (122514847646283) false).map Grid.toRows)
private def box27686_13_gram1297_left : Option (Grid 12) := box27686_13_gram1297_leftRows.map Grid.ofRows
private theorem box27686_13_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1297_run0 0 0 3 7 (122514847646283) false = box27686_13_gram1297_left := by decide +kernel

private def box27686_13_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1297_run0 0 0 3 7 (122514847646283) true).map Grid.toRows)
private def box27686_13_gram1297_right : Option (Grid 12) := box27686_13_gram1297_rightRows.map Grid.ofRows
private theorem box27686_13_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1297_run0 0 0 3 7 (122514847646283) true = box27686_13_gram1297_right := by decide +kernel

private def box27686_13_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1297_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_13_gram1298_run0 : Option (Grid 12) := box27686_13_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1298_run0_eq : (box27686_13_gram1297_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_13_gram1298_run0 := by decide +kernel

private theorem box27686_13_gram1298_run : box27686_13_gram1297_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_13_gram1298_run0 :=
  box27686_13_gram1298_run0_eq

private def box27686_13_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1298_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1298_left : Option (Grid 12) := box27686_13_gram1298_leftRows.map Grid.ofRows
private theorem box27686_13_gram1298_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1298_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1298_left := by decide +kernel

private def box27686_13_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1298_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1298_right : Option (Grid 12) := box27686_13_gram1298_rightRows.map Grid.ofRows
private theorem box27686_13_gram1298_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1298_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1298_right := by decide +kernel

private def box27686_13_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1298_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840632061a5a62161a5a271a62184a0849021309753615252a19571a271a0519541503184a032702130527380739753914387a1547153717051403132a043a787a3a07375a1a471a371a271a051))).map Grid.toRows)
private def box27686_13_gram1299_run0 : Option (Grid 12) := box27686_13_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1299_run0_eq : (box27686_13_gram1298_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867176219840632061a5a62161a5a271a62184a0849021309753615252a19571a271a0519541503184a032702130527380739753914387a1547153717051403132a043a787a3a07375a1a471a371a271a051)) = box27686_13_gram1299_run0 := by decide +kernel

private def box27686_13_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1299_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696756375867176219840632061a5a62161a5a271a621))).map Grid.toRows)
private def box27686_13_gram1299_run32 : Option (Grid 12) := box27686_13_gram1299_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1299_run32_eq : (box27686_13_gram1299_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696756375867176219840632061a5a62161a5a271a621)) = box27686_13_gram1299_run32 := by decide +kernel

private theorem box27686_13_gram1299_run : box27686_13_gram1298_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b696756375867176219840632061a5a62161a5a271a62184a0849021309753615252a19571a271a0519541503184a032702130527380739753914387a1547153717051403132a043a787a3a07375a1a471a371a271a051) = box27686_13_gram1299_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b696756375867176219840632061a5a62161a5a271a62184a0849021309753615252a19571a271a0519541503184a032702130527380739753914387a1547153717051403132a043a787a3a07375a1a471a371a271a051 box27686_13_gram1299_run0_eq (box27686_13_gram1299_run32_eq)

def box27686_13_gram1299 : Tree 12 := .close 47 0x63b996b8b39898b696756375867176219840632061a5a62161a5a271a62184a0849021309753615252a19571a271a0519541503184a032702130527380739753914387a1547153717051403132a043a787a3a07375a1a471a371a271a051
private theorem box27686_13_gram1299_checked : box27686_13_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1298_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1299_run (by decide +kernel)

private def box27686_13_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1298_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_13_gram1300_run0 : Option (Grid 12) := box27686_13_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1300_run0_eq : (box27686_13_gram1298_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_13_gram1300_run0 := by decide +kernel

private theorem box27686_13_gram1300_run : box27686_13_gram1298_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_13_gram1300_run0 :=
  box27686_13_gram1300_run0_eq

def box27686_13_gram1300 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_13_gram1300_checked : box27686_13_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1298_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1300_run (by decide +kernel)

def box27686_13_gram1298 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (125100074796425) box27686_13_gram1299 box27686_13_gram1300
private theorem box27686_13_gram1298_checked : box27686_13_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1297_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1298_run box27686_13_gram1298_left_eq box27686_13_gram1298_right_eq box27686_13_gram1299_checked box27686_13_gram1300_checked

private def box27686_13_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1297_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a098402130321043a78493a07376a2a37261529571a2715271405154315231503184a0327098308230213084a732a7a07380739143a372a3715371437132719731873175317031))).map Grid.toRows)
private def box27686_13_gram1301_run0 : Option (Grid 12) := box27686_13_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1301_run0_eq : (box27686_13_gram1297_right.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a098402130321043a78493a07376a2a37261529571a2715271405154315231503184a0327098308230213084a732a7a07380739143a372a3715371437132719731873175317031)) = box27686_13_gram1301_run0 := by decide +kernel

private def box27686_13_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1301_run0.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021303210))).map Grid.toRows)
private def box27686_13_gram1301_run32 : Option (Grid 12) := box27686_13_gram1301_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1301_run32_eq : (box27686_13_gram1301_run0.bind (run row27686Orientation.signs 32 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021303210)) = box27686_13_gram1301_run32 := by decide +kernel

private def box27686_13_gram1301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1301_run32.bind (run row27686Orientation.signs 3 0x98b686a598a3))).map Grid.toRows)
private def box27686_13_gram1301_run64 : Option (Grid 12) := box27686_13_gram1301_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1301_run64_eq : (box27686_13_gram1301_run32.bind (run row27686Orientation.signs 3 0x98b686a598a3)) = box27686_13_gram1301_run64 := by decide +kernel

private theorem box27686_13_gram1301_run : box27686_13_gram1297_right.bind (run row27686Orientation.signs 67 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a098402130321043a78493a07376a2a37261529571a2715271405154315231503184a0327098308230213084a732a7a07380739143a372a3715371437132719731873175317031) = box27686_13_gram1301_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a098402130321043a78493a07376a2a37261529571a2715271405154315231503184a0327098308230213084a732a7a07380739143a372a3715371437132719731873175317031 box27686_13_gram1301_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a0984021303210 box27686_13_gram1301_run32_eq (box27686_13_gram1301_run64_eq))

def box27686_13_gram1301 : Tree 12 := .close 67 0x98b686a598a385a3a983857387a2a382a372a2718261a62182a0a94098402130321086b996756175a0738073975387a2a372a271405195415431762184a082a098402130321043a78493a07376a2a37261529571a2715271405154315231503184a0327098308230213084a732a7a07380739143a372a3715371437132719731873175317031
private theorem box27686_13_gram1301_checked : box27686_13_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1297_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1301_run (by decide +kernel)

def box27686_13_gram1297 : Tree 12 := .split 21 0x3210a27121303210213032104351a05140515031213054715371705132a7504375a1a4715471a3714371 3 7 (122514847646283) box27686_13_gram1298 box27686_13_gram1301
private theorem box27686_13_gram1297_checked : box27686_13_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1296_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1297_run box27686_13_gram1297_left_eq box27686_13_gram1297_right_eq box27686_13_gram1298_checked box27686_13_gram1301_checked

private def box27686_13_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1296_right.bind (run row27686Orientation.signs 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_13_gram1302_run0 : Option (Grid 12) := box27686_13_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1302_run0_eq : (box27686_13_gram1296_right.bind (run row27686Orientation.signs 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371)) = box27686_13_gram1302_run0 := by decide +kernel

private theorem box27686_13_gram1302_run : box27686_13_gram1296_right.bind (run row27686Orientation.signs 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371) = box27686_13_gram1302_run0 :=
  box27686_13_gram1302_run0_eq

def box27686_13_gram1302 : Tree 12 := .close 14 0x10a3a372a2712130321021a7a2712130321021a7a271213032a7a371
private theorem box27686_13_gram1302_checked : box27686_13_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1296_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1302_run (by decide +kernel)

def box27686_13_gram1296 : Tree 12 := .split 1 0x75a1 1 7 (-37020257933287) box27686_13_gram1297 box27686_13_gram1302
private theorem box27686_13_gram1296_checked : box27686_13_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1295_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1296_run box27686_13_gram1296_left_eq box27686_13_gram1296_right_eq box27686_13_gram1297_checked box27686_13_gram1302_checked

private def box27686_13_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1295_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a351))).map Grid.toRows)
private def box27686_13_gram1303_run0 : Option (Grid 12) := box27686_13_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1303_run0_eq : (box27686_13_gram1295_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a351)) = box27686_13_gram1303_run0 := by decide +kernel

private theorem box27686_13_gram1303_run : box27686_13_gram1295_right.bind (run row27686Orientation.signs 5 0x21303210213032a7a351) = box27686_13_gram1303_run0 :=
  box27686_13_gram1303_run0_eq

private def box27686_13_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1303_run0 0 0 1 7 (-37020257933287) false).map Grid.toRows)
private def box27686_13_gram1303_left : Option (Grid 12) := box27686_13_gram1303_leftRows.map Grid.ofRows
private theorem box27686_13_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1303_run0 0 0 1 7 (-37020257933287) false = box27686_13_gram1303_left := by decide +kernel

private def box27686_13_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1303_run0 0 0 1 7 (-37020257933287) true).map Grid.toRows)
private def box27686_13_gram1303_right : Option (Grid 12) := box27686_13_gram1303_rightRows.map Grid.ofRows
private theorem box27686_13_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1303_run0 0 0 1 7 (-37020257933287) true = box27686_13_gram1303_right := by decide +kernel

private def box27686_13_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1303_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_13_gram1304_run0 : Option (Grid 12) := box27686_13_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1304_run0_eq : (box27686_13_gram1303_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_13_gram1304_run0 := by decide +kernel

private theorem box27686_13_gram1304_run : box27686_13_gram1303_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_13_gram1304_run0 :=
  box27686_13_gram1304_run0_eq

def box27686_13_gram1304 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_13_gram1304_checked : box27686_13_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1303_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1304_run (by decide +kernel)

private def box27686_13_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1303_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_13_gram1305_run0 : Option (Grid 12) := box27686_13_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1305_run0_eq : (box27686_13_gram1303_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_13_gram1305_run0 := by decide +kernel

private theorem box27686_13_gram1305_run : box27686_13_gram1303_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_13_gram1305_run0 :=
  box27686_13_gram1305_run0_eq

def box27686_13_gram1305 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_13_gram1305_checked : box27686_13_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1303_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1305_run (by decide +kernel)

def box27686_13_gram1303 : Tree 12 := .split 5 0x21303210213032a7a351 1 7 (-37020257933287) box27686_13_gram1304 box27686_13_gram1305
private theorem box27686_13_gram1303_checked : box27686_13_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1295_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1303_run box27686_13_gram1303_left_eq box27686_13_gram1303_right_eq box27686_13_gram1304_checked box27686_13_gram1305_checked

def box27686_13_gram1295 : Tree 12 := .split 5 0x3210a273213032a7a371 1 10 (136710626180799) box27686_13_gram1296 box27686_13_gram1303
private theorem box27686_13_gram1295_checked : box27686_13_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1294_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1295_run box27686_13_gram1295_left_eq box27686_13_gram1295_right_eq box27686_13_gram1296_checked box27686_13_gram1303_checked

private def box27686_13_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1294_right.bind (run row27686Orientation.signs 32 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a32121303210a27121303210a2732130321032a7a2732173a371))).map Grid.toRows)
private def box27686_13_gram1306_run0 : Option (Grid 12) := box27686_13_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1306_run0_eq : (box27686_13_gram1294_right.bind (run row27686Orientation.signs 32 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a32121303210a27121303210a2732130321032a7a2732173a371)) = box27686_13_gram1306_run0 := by decide +kernel

private def box27686_13_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1306_run0.bind (run row27686Orientation.signs 7 0xa372a2515231a3212130321032a7))).map Grid.toRows)
private def box27686_13_gram1306_run32 : Option (Grid 12) := box27686_13_gram1306_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1306_run32_eq : (box27686_13_gram1306_run0.bind (run row27686Orientation.signs 7 0xa372a2515231a3212130321032a7)) = box27686_13_gram1306_run32 := by decide +kernel

private theorem box27686_13_gram1306_run : box27686_13_gram1294_right.bind (run row27686Orientation.signs 39 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a32121303210a27121303210a2732130321032a7a2732173a371) = box27686_13_gram1306_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a32121303210a27121303210a2732130321032a7a2732173a371 box27686_13_gram1306_run0_eq (box27686_13_gram1306_run32_eq)

def box27686_13_gram1306 : Tree 12 := .close 39 0xa372a2515231a3212130321032a7a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a3212130321032a7a32121303210a27121303210a2732130321032a7a2732173a371
private theorem box27686_13_gram1306_checked : box27686_13_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1294_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1306_run (by decide +kernel)

def box27686_13_gram1294 : Tree 12 := .split 0 0x0 3 7 (134494717194963) box27686_13_gram1295 box27686_13_gram1306
private theorem box27686_13_gram1294_checked : box27686_13_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1292_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1294_run box27686_13_gram1294_left_eq box27686_13_gram1294_right_eq box27686_13_gram1295_checked box27686_13_gram1306_checked

def box27686_13_gram1292 : Tree 12 := .split 0 0x0 1 7 (-53435403529511) box27686_13_gram1293 box27686_13_gram1294
private theorem box27686_13_gram1292_checked : box27686_13_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1291_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1292_run box27686_13_gram1292_left_eq box27686_13_gram1292_right_eq box27686_13_gram1293_checked box27686_13_gram1294_checked

private def box27686_13_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1291_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_13_gram1307_run0 : Option (Grid 12) := box27686_13_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1307_run0_eq : (box27686_13_gram1291_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_13_gram1307_run0 := by decide +kernel

private theorem box27686_13_gram1307_run : box27686_13_gram1291_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_13_gram1307_run0 :=
  box27686_13_gram1307_run0_eq

def box27686_13_gram1307 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_13_gram1307_checked : box27686_13_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1291_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1307_run (by decide +kernel)

def box27686_13_gram1291 : Tree 12 := .split 0 0x0 1 10 (159931728949547) box27686_13_gram1292 box27686_13_gram1307
private theorem box27686_13_gram1291_checked : box27686_13_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1290_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1291_run box27686_13_gram1291_left_eq box27686_13_gram1291_right_eq box27686_13_gram1292_checked box27686_13_gram1307_checked

private def box27686_13_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1290_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_13_gram1308_run0 : Option (Grid 12) := box27686_13_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1308_run0_eq : (box27686_13_gram1290_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_13_gram1308_run0 := by decide +kernel

private theorem box27686_13_gram1308_run : box27686_13_gram1290_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_13_gram1308_run0 :=
  box27686_13_gram1308_run0_eq

def box27686_13_gram1308 : Tree 12 := .close 1 0x7043
private theorem box27686_13_gram1308_checked : box27686_13_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1290_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1308_run (by decide +kernel)

def box27686_13_gram1290 : Tree 12 := .split 0 0x0 3 7 (158454456292323) box27686_13_gram1291 box27686_13_gram1308
private theorem box27686_13_gram1290_checked : box27686_13_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1288_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1290_run box27686_13_gram1290_left_eq box27686_13_gram1290_right_eq box27686_13_gram1291_checked box27686_13_gram1308_checked

def box27686_13_gram1288 : Tree 12 := .split 0 0x0 1 7 (-86265694721959) box27686_13_gram1289 box27686_13_gram1290
theorem box27686_13_gram1288_checked : box27686_13_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1224_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1288_run box27686_13_gram1288_left_eq box27686_13_gram1288_right_eq box27686_13_gram1289_checked box27686_13_gram1290_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
