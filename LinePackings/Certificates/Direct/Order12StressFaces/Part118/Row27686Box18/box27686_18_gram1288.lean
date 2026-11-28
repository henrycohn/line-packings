module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1287_left.bind (run row27686Orientation.signs 8 0x637253713210217375a1a47121303210))).map Grid.toRows)
private def box27686_18_gram1288_run0 : Option (Grid 12) := box27686_18_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1288_run0_eq : (box27686_18_gram1287_left.bind (run row27686Orientation.signs 8 0x637253713210217375a1a47121303210)) = box27686_18_gram1288_run0 := by decide +kernel

private theorem box27686_18_gram1288_run : box27686_18_gram1287_left.bind (run row27686Orientation.signs 8 0x637253713210217375a1a47121303210) = box27686_18_gram1288_run0 :=
  box27686_18_gram1288_run0_eq

private def box27686_18_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1288_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram1288_left : Option (Grid 12) := box27686_18_gram1288_leftRows.map Grid.ofRows
private theorem box27686_18_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1288_run0 0 0 3 7 (52482361949914) false = box27686_18_gram1288_left := by decide +kernel

private def box27686_18_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1288_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram1288_right : Option (Grid 12) := box27686_18_gram1288_rightRows.map Grid.ofRows
private theorem box27686_18_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1288_run0 0 0 3 7 (52482361949914) true = box27686_18_gram1288_right := by decide +kernel

private def box27686_18_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1288_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62121303210217321303210217321303210217321303210a273217321303210213032102173765361522130321043a752732173a3715371))).map Grid.toRows)
private def box27686_18_gram1289_run0 : Option (Grid 12) := box27686_18_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1289_run0_eq : (box27686_18_gram1288_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62121303210217321303210217321303210217321303210a273217321303210213032102173765361522130321043a752732173a3715371)) = box27686_18_gram1289_run0 := by decide +kernel

private theorem box27686_18_gram1289_run : box27686_18_gram1288_left.bind (run row27686Orientation.signs 31 0x61a5a62161a5a62121303210217321303210217321303210217321303210a273217321303210213032102173765361522130321043a752732173a3715371) = box27686_18_gram1289_run0 :=
  box27686_18_gram1289_run0_eq

private def box27686_18_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1289_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1289_left : Option (Grid 12) := box27686_18_gram1289_leftRows.map Grid.ofRows
private theorem box27686_18_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1289_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1289_left := by decide +kernel

private def box27686_18_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1289_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1289_right : Option (Grid 12) := box27686_18_gram1289_rightRows.map Grid.ofRows
private theorem box27686_18_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1289_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1289_right := by decide +kernel

private def box27686_18_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1289_left.bind (run row27686Orientation.signs 8 0x97319140403187a39143437170317621))).map Grid.toRows)
private def box27686_18_gram1290_run0 : Option (Grid 12) := box27686_18_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1290_run0_eq : (box27686_18_gram1289_left.bind (run row27686Orientation.signs 8 0x97319140403187a39143437170317621)) = box27686_18_gram1290_run0 := by decide +kernel

private theorem box27686_18_gram1290_run : box27686_18_gram1289_left.bind (run row27686Orientation.signs 8 0x97319140403187a39143437170317621) = box27686_18_gram1290_run0 :=
  box27686_18_gram1290_run0_eq

private def box27686_18_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1290_run0 0 0 1 10 (126678450561650) false).map Grid.toRows)
private def box27686_18_gram1290_left : Option (Grid 12) := box27686_18_gram1290_leftRows.map Grid.ofRows
private theorem box27686_18_gram1290_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1290_run0 0 0 1 10 (126678450561650) false = box27686_18_gram1290_left := by decide +kernel

private def box27686_18_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1290_run0 0 0 1 10 (126678450561650) true).map Grid.toRows)
private def box27686_18_gram1290_right : Option (Grid 12) := box27686_18_gram1290_rightRows.map Grid.ofRows
private theorem box27686_18_gram1290_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1290_run0 0 0 1 10 (126678450561650) true = box27686_18_gram1290_right := by decide +kernel

private def box27686_18_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1290_left.bind (run row27686Orientation.signs 21 0x81628132826186b996b898b696718621984084a7617587a382a380a3a2738273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1291_run0 : Option (Grid 12) := box27686_18_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1291_run0_eq : (box27686_18_gram1290_left.bind (run row27686Orientation.signs 21 0x81628132826186b996b898b696718621984084a7617587a382a380a3a2738273a07387a175a1a471a371)) = box27686_18_gram1291_run0 := by decide +kernel

private theorem box27686_18_gram1291_run : box27686_18_gram1290_left.bind (run row27686Orientation.signs 21 0x81628132826186b996b898b696718621984084a7617587a382a380a3a2738273a07387a175a1a471a371) = box27686_18_gram1291_run0 :=
  box27686_18_gram1291_run0_eq

def box27686_18_gram1291 : Tree 12 := .close 21 0x81628132826186b996b898b696718621984084a7617587a382a380a3a2738273a07387a175a1a471a371
private theorem box27686_18_gram1291_checked : box27686_18_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1290_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1291_run (by decide +kernel)

private def box27686_18_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1290_right.bind (run row27686Orientation.signs 12 0x87a1817387a1817387a1817387a1617587a375a1a471a371))).map Grid.toRows)
private def box27686_18_gram1292_run0 : Option (Grid 12) := box27686_18_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1292_run0_eq : (box27686_18_gram1290_right.bind (run row27686Orientation.signs 12 0x87a1817387a1817387a1817387a1617587a375a1a471a371)) = box27686_18_gram1292_run0 := by decide +kernel

private theorem box27686_18_gram1292_run : box27686_18_gram1290_right.bind (run row27686Orientation.signs 12 0x87a1817387a1817387a1817387a1617587a375a1a471a371) = box27686_18_gram1292_run0 :=
  box27686_18_gram1292_run0_eq

private def box27686_18_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1292_run0 0 0 3 7 (46527932630512) false).map Grid.toRows)
private def box27686_18_gram1292_left : Option (Grid 12) := box27686_18_gram1292_leftRows.map Grid.ofRows
private theorem box27686_18_gram1292_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1292_run0 0 0 3 7 (46527932630512) false = box27686_18_gram1292_left := by decide +kernel

private def box27686_18_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1292_run0 0 0 3 7 (46527932630512) true).map Grid.toRows)
private def box27686_18_gram1292_right : Option (Grid 12) := box27686_18_gram1292_rightRows.map Grid.ofRows
private theorem box27686_18_gram1292_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1292_run0 0 0 3 7 (46527932630512) true = box27686_18_gram1292_right := by decide +kernel

private def box27686_18_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1292_left.bind (run row27686Orientation.signs 32 0x857686a587a385a375a38573a38276326371826176212130321086b963b996b8b39898b661a582a3a27382738173217387a1967186719731a621762198402130321084a787a380a3a27381732173a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1293_run0 : Option (Grid 12) := box27686_18_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1293_run0_eq : (box27686_18_gram1292_left.bind (run row27686Orientation.signs 32 0x857686a587a385a375a38573a38276326371826176212130321086b963b996b8b39898b661a582a3a27382738173217387a1967186719731a621762198402130321084a787a380a3a27381732173a07380739143a072a371537143717031)) = box27686_18_gram1293_run0 := by decide +kernel

private def box27686_18_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1293_run0.bind (run row27686Orientation.signs 15 0x857686a587a385a375a38573a38276326371826176212130321086b963b9))).map Grid.toRows)
private def box27686_18_gram1293_run32 : Option (Grid 12) := box27686_18_gram1293_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1293_run32_eq : (box27686_18_gram1293_run0.bind (run row27686Orientation.signs 15 0x857686a587a385a375a38573a38276326371826176212130321086b963b9)) = box27686_18_gram1293_run32 := by decide +kernel

private theorem box27686_18_gram1293_run : box27686_18_gram1292_left.bind (run row27686Orientation.signs 47 0x857686a587a385a375a38573a38276326371826176212130321086b963b996b8b39898b661a582a3a27382738173217387a1967186719731a621762198402130321084a787a380a3a27381732173a07380739143a072a371537143717031) = box27686_18_gram1293_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x857686a587a385a375a38573a38276326371826176212130321086b963b996b8b39898b661a582a3a27382738173217387a1967186719731a621762198402130321084a787a380a3a27381732173a07380739143a072a371537143717031 box27686_18_gram1293_run0_eq (box27686_18_gram1293_run32_eq)

def box27686_18_gram1293 : Tree 12 := .close 47 0x857686a587a385a375a38573a38276326371826176212130321086b963b996b8b39898b661a582a3a27382738173217387a1967186719731a621762198402130321084a787a380a3a27381732173a07380739143a072a371537143717031
private theorem box27686_18_gram1293_checked : box27686_18_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1292_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1293_run (by decide +kernel)

private def box27686_18_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1292_right.bind (run row27686Orientation.signs 31 0x76327681321086b963b996b8b39898b661a581739671a62186217621984084a787a382a380a3a273827381732173a07380739143a3716371437197317031))).map Grid.toRows)
private def box27686_18_gram1294_run0 : Option (Grid 12) := box27686_18_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1294_run0_eq : (box27686_18_gram1292_right.bind (run row27686Orientation.signs 31 0x76327681321086b963b996b8b39898b661a581739671a62186217621984084a787a382a380a3a273827381732173a07380739143a3716371437197317031)) = box27686_18_gram1294_run0 := by decide +kernel

private theorem box27686_18_gram1294_run : box27686_18_gram1292_right.bind (run row27686Orientation.signs 31 0x76327681321086b963b996b8b39898b661a581739671a62186217621984084a787a382a380a3a273827381732173a07380739143a3716371437197317031) = box27686_18_gram1294_run0 :=
  box27686_18_gram1294_run0_eq

def box27686_18_gram1294 : Tree 12 := .close 31 0x76327681321086b963b996b8b39898b661a581739671a62186217621984084a787a382a380a3a273827381732173a07380739143a3716371437197317031
private theorem box27686_18_gram1294_checked : box27686_18_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1292_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1294_run (by decide +kernel)

def box27686_18_gram1292 : Tree 12 := .split 12 0x87a1817387a1817387a1817387a1617587a375a1a471a371 3 7 (46527932630512) box27686_18_gram1293 box27686_18_gram1294
private theorem box27686_18_gram1292_checked : box27686_18_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1290_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1292_run box27686_18_gram1292_left_eq box27686_18_gram1292_right_eq box27686_18_gram1293_checked box27686_18_gram1294_checked

def box27686_18_gram1290 : Tree 12 := .split 8 0x97319140403187a39143437170317621 1 10 (126678450561650) box27686_18_gram1291 box27686_18_gram1292
private theorem box27686_18_gram1290_checked : box27686_18_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1289_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1290_run box27686_18_gram1290_left_eq box27686_18_gram1290_right_eq box27686_18_gram1291_checked box27686_18_gram1292_checked

private def box27686_18_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1289_right.bind (run row27686Orientation.signs 27 0x6021617564717621213032106175213032107032213032109140213032102173403176212130321043a7217375a15471a37143717031))).map Grid.toRows)
private def box27686_18_gram1295_run0 : Option (Grid 12) := box27686_18_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1295_run0_eq : (box27686_18_gram1289_right.bind (run row27686Orientation.signs 27 0x6021617564717621213032106175213032107032213032109140213032102173403176212130321043a7217375a15471a37143717031)) = box27686_18_gram1295_run0 := by decide +kernel

private theorem box27686_18_gram1295_run : box27686_18_gram1289_right.bind (run row27686Orientation.signs 27 0x6021617564717621213032106175213032107032213032109140213032102173403176212130321043a7217375a15471a37143717031) = box27686_18_gram1295_run0 :=
  box27686_18_gram1295_run0_eq

private def box27686_18_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1295_run0 0 0 1 10 (126678450561650) false).map Grid.toRows)
private def box27686_18_gram1295_left : Option (Grid 12) := box27686_18_gram1295_leftRows.map Grid.ofRows
private theorem box27686_18_gram1295_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1295_run0 0 0 1 10 (126678450561650) false = box27686_18_gram1295_left := by decide +kernel

private def box27686_18_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1295_run0 0 0 1 10 (126678450561650) true).map Grid.toRows)
private def box27686_18_gram1295_right : Option (Grid 12) := box27686_18_gram1295_rightRows.map Grid.ofRows
private theorem box27686_18_gram1295_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1295_run0 0 0 1 10 (126678450561650) true = box27686_18_gram1295_right := by decide +kernel

private def box27686_18_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1295_left.bind (run row27686Orientation.signs 30 0x63b8b3a6ba866375a6537632867163b996b8b39898b681738671637153719840964084a76475617587a380a3a073807387a175a164a154a1a371a621))).map Grid.toRows)
private def box27686_18_gram1296_run0 : Option (Grid 12) := box27686_18_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1296_run0_eq : (box27686_18_gram1295_left.bind (run row27686Orientation.signs 30 0x63b8b3a6ba866375a6537632867163b996b8b39898b681738671637153719840964084a76475617587a380a3a073807387a175a164a154a1a371a621)) = box27686_18_gram1296_run0 := by decide +kernel

private theorem box27686_18_gram1296_run : box27686_18_gram1295_left.bind (run row27686Orientation.signs 30 0x63b8b3a6ba866375a6537632867163b996b8b39898b681738671637153719840964084a76475617587a380a3a073807387a175a164a154a1a371a621) = box27686_18_gram1296_run0 :=
  box27686_18_gram1296_run0_eq

def box27686_18_gram1296 : Tree 12 := .close 30 0x63b8b3a6ba866375a6537632867163b996b8b39898b681738671637153719840964084a76475617587a380a3a073807387a175a164a154a1a371a621
private theorem box27686_18_gram1296_checked : box27686_18_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1295_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1296_run (by decide +kernel)

private def box27686_18_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1295_right.bind (run row27686Orientation.signs 28 0x98b6a94096406475957485739143a072b162867164715371973140317621602143a7617587a3a273a07387a175a164a154a1a471a371a621))).map Grid.toRows)
private def box27686_18_gram1297_run0 : Option (Grid 12) := box27686_18_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1297_run0_eq : (box27686_18_gram1295_right.bind (run row27686Orientation.signs 28 0x98b6a94096406475957485739143a072b162867164715371973140317621602143a7617587a3a273a07387a175a164a154a1a471a371a621)) = box27686_18_gram1297_run0 := by decide +kernel

private theorem box27686_18_gram1297_run : box27686_18_gram1295_right.bind (run row27686Orientation.signs 28 0x98b6a94096406475957485739143a072b162867164715371973140317621602143a7617587a3a273a07387a175a164a154a1a471a371a621) = box27686_18_gram1297_run0 :=
  box27686_18_gram1297_run0_eq

private def box27686_18_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1297_run0 0 0 3 7 (46527932630512) false).map Grid.toRows)
private def box27686_18_gram1297_left : Option (Grid 12) := box27686_18_gram1297_leftRows.map Grid.ofRows
private theorem box27686_18_gram1297_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1297_run0 0 0 3 7 (46527932630512) false = box27686_18_gram1297_left := by decide +kernel

private def box27686_18_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1297_run0 0 0 3 7 (46527932630512) true).map Grid.toRows)
private def box27686_18_gram1297_right : Option (Grid 12) := box27686_18_gram1297_rightRows.map Grid.ofRows
private theorem box27686_18_gram1297_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1297_run0 0 0 3 7 (46527932630512) true = box27686_18_gram1297_right := by decide +kernel

private def box27686_18_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1297_left.bind (run row27686Orientation.signs 32 0xb265b593b283827352739543b571b3713210b1766175b7949574b193914382a1b3819731762191402130321043a7b176b1756175b79487a375a390a3b7832173a073975395437032a37153719731))).map Grid.toRows)
private def box27686_18_gram1298_run0 : Option (Grid 12) := box27686_18_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1298_run0_eq : (box27686_18_gram1297_left.bind (run row27686Orientation.signs 32 0xb265b593b283827352739543b571b3713210b1766175b7949574b193914382a1b3819731762191402130321043a7b176b1756175b79487a375a390a3b7832173a073975395437032a37153719731)) = box27686_18_gram1298_run0 := by decide +kernel

private def box27686_18_gram1298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1298_run0.bind (run row27686Orientation.signs 7 0xb265b593b283827352739543b571))).map Grid.toRows)
private def box27686_18_gram1298_run32 : Option (Grid 12) := box27686_18_gram1298_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1298_run32_eq : (box27686_18_gram1298_run0.bind (run row27686Orientation.signs 7 0xb265b593b283827352739543b571)) = box27686_18_gram1298_run32 := by decide +kernel

private theorem box27686_18_gram1298_run : box27686_18_gram1297_left.bind (run row27686Orientation.signs 39 0xb265b593b283827352739543b571b3713210b1766175b7949574b193914382a1b3819731762191402130321043a7b176b1756175b79487a375a390a3b7832173a073975395437032a37153719731) = box27686_18_gram1298_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb265b593b283827352739543b571b3713210b1766175b7949574b193914382a1b3819731762191402130321043a7b176b1756175b79487a375a390a3b7832173a073975395437032a37153719731 box27686_18_gram1298_run0_eq (box27686_18_gram1298_run32_eq)

def box27686_18_gram1298 : Tree 12 := .close 39 0xb265b593b283827352739543b571b3713210b1766175b7949574b193914382a1b3819731762191402130321043a7b176b1756175b79487a375a390a3b7832173a073975395437032a37153719731
private theorem box27686_18_gram1298_checked : box27686_18_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1297_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1298_run (by decide +kernel)

private def box27686_18_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1297_right.bind (run row27686Orientation.signs 32 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073985395439143a072703282a18671534197314031a62176216021a940964021303210b39843a787a390a38573a2732173a073985395439143a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1299_run0 : Option (Grid 12) := box27686_18_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1299_run0_eq : (box27686_18_gram1297_right.bind (run row27686Orientation.signs 32 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073985395439143a072703282a18671534197314031a62176216021a940964021303210b39843a787a390a38573a2732173a073985395439143a072a37143717031)) = box27686_18_gram1299_run0 := by decide +kernel

private def box27686_18_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1299_run0.bind (run row27686Orientation.signs 32 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073))).map Grid.toRows)
private def box27686_18_gram1299_run32 : Option (Grid 12) := box27686_18_gram1299_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1299_run32_eq : (box27686_18_gram1299_run0.bind (run row27686Orientation.signs 32 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073)) = box27686_18_gram1299_run32 := by decide +kernel

private def box27686_18_gram1299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1299_run32.bind (run row27686Orientation.signs 7 0x81b991b898b681b6b17661a56175))).map Grid.toRows)
private def box27686_18_gram1299_run64 : Option (Grid 12) := box27686_18_gram1299_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1299_run64_eq : (box27686_18_gram1299_run32.bind (run row27686Orientation.signs 7 0x81b991b898b681b6b17661a56175)) = box27686_18_gram1299_run64 := by decide +kernel

private theorem box27686_18_gram1299_run : box27686_18_gram1297_right.bind (run row27686Orientation.signs 71 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073985395439143a072703282a18671534197314031a62176216021a940964021303210b39843a787a390a38573a2732173a073985395439143a072a37143717031) = box27686_18_gram1299_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073985395439143a072703282a18671534197314031a62176216021a940964021303210b39843a787a390a38573a2732173a073985395439143a072a37143717031 box27686_18_gram1299_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073 box27686_18_gram1299_run32_eq (box27686_18_gram1299_run64_eq))

def box27686_18_gram1299 : Tree 12 := .close 71 0x81b991b898b681b6b17661a56175b193b783a65398a2763287a1b781637182618621762192a0a94096402130321063b9b39898b6b17661a56475b79492a382a390a3b193b783a27382738173a073985395439143a072703282a18671534197314031a62176216021a940964021303210b39843a787a390a38573a2732173a073985395439143a072a37143717031
private theorem box27686_18_gram1299_checked : box27686_18_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1297_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1299_run (by decide +kernel)

def box27686_18_gram1297 : Tree 12 := .split 28 0x98b6a94096406475957485739143a072b162867164715371973140317621602143a7617587a3a273a07387a175a164a154a1a471a371a621 3 7 (46527932630512) box27686_18_gram1298 box27686_18_gram1299
private theorem box27686_18_gram1297_checked : box27686_18_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1295_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1297_run box27686_18_gram1297_left_eq box27686_18_gram1297_right_eq box27686_18_gram1298_checked box27686_18_gram1299_checked

def box27686_18_gram1295 : Tree 12 := .split 27 0x6021617564717621213032106175213032107032213032109140213032102173403176212130321043a7217375a15471a37143717031 1 10 (126678450561650) box27686_18_gram1296 box27686_18_gram1297
private theorem box27686_18_gram1295_checked : box27686_18_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1289_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1295_run box27686_18_gram1295_left_eq box27686_18_gram1295_right_eq box27686_18_gram1296_checked box27686_18_gram1297_checked

def box27686_18_gram1289 : Tree 12 := .split 31 0x61a5a62161a5a62121303210217321303210217321303210217321303210a273217321303210213032102173765361522130321043a752732173a3715371 1 7 (-34816164198943) box27686_18_gram1290 box27686_18_gram1295
private theorem box27686_18_gram1289_checked : box27686_18_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1288_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1289_run box27686_18_gram1289_left_eq box27686_18_gram1289_right_eq box27686_18_gram1290_checked box27686_18_gram1295_checked

private def box27686_18_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1288_right.bind (run row27686Orientation.signs 7 0x321052732130321043a72173a371))).map Grid.toRows)
private def box27686_18_gram1300_run0 : Option (Grid 12) := box27686_18_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1300_run0_eq : (box27686_18_gram1288_right.bind (run row27686Orientation.signs 7 0x321052732130321043a72173a371)) = box27686_18_gram1300_run0 := by decide +kernel

private theorem box27686_18_gram1300_run : box27686_18_gram1288_right.bind (run row27686Orientation.signs 7 0x321052732130321043a72173a371) = box27686_18_gram1300_run0 :=
  box27686_18_gram1300_run0_eq

private def box27686_18_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1300_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1300_left : Option (Grid 12) := box27686_18_gram1300_leftRows.map Grid.ofRows
private theorem box27686_18_gram1300_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1300_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1300_left := by decide +kernel

private def box27686_18_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1300_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1300_right : Option (Grid 12) := box27686_18_gram1300_rightRows.map Grid.ofRows
private theorem box27686_18_gram1300_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1300_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1300_right := by decide +kernel

private def box27686_18_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1300_left.bind (run row27686Orientation.signs 32 0x61752173762132106175762161a5217376539731a6219140321061a59574a2732173a653635254715371403197403210527321739143a07275a1a371537143717031))).map Grid.toRows)
private def box27686_18_gram1301_run0 : Option (Grid 12) := box27686_18_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1301_run0_eq : (box27686_18_gram1300_left.bind (run row27686Orientation.signs 32 0x61752173762132106175762161a5217376539731a6219140321061a59574a2732173a653635254715371403197403210527321739143a07275a1a371537143717031)) = box27686_18_gram1301_run0 := by decide +kernel

private def box27686_18_gram1301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1301_run0.bind (run row27686Orientation.signs 1 0x6175))).map Grid.toRows)
private def box27686_18_gram1301_run32 : Option (Grid 12) := box27686_18_gram1301_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1301_run32_eq : (box27686_18_gram1301_run0.bind (run row27686Orientation.signs 1 0x6175)) = box27686_18_gram1301_run32 := by decide +kernel

private theorem box27686_18_gram1301_run : box27686_18_gram1300_left.bind (run row27686Orientation.signs 33 0x61752173762132106175762161a5217376539731a6219140321061a59574a2732173a653635254715371403197403210527321739143a07275a1a371537143717031) = box27686_18_gram1301_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61752173762132106175762161a5217376539731a6219140321061a59574a2732173a653635254715371403197403210527321739143a07275a1a371537143717031 box27686_18_gram1301_run0_eq (box27686_18_gram1301_run32_eq)

private def box27686_18_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1301_run32 0 0 1 10 (126678450561650) false).map Grid.toRows)
private def box27686_18_gram1301_left : Option (Grid 12) := box27686_18_gram1301_leftRows.map Grid.ofRows
private theorem box27686_18_gram1301_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1301_run32 0 0 1 10 (126678450561650) false = box27686_18_gram1301_left := by decide +kernel

private def box27686_18_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1301_run32 0 0 1 10 (126678450561650) true).map Grid.toRows)
private def box27686_18_gram1301_right : Option (Grid 12) := box27686_18_gram1301_rightRows.map Grid.ofRows
private theorem box27686_18_gram1301_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1301_run32 0 0 1 10 (126678450561650) true = box27686_18_gram1301_right := by decide +kernel

private def box27686_18_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1301_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b660529671867197315031984086b996b898b65273817380735073975395439143967186716471547153714031984084a743a7617587a380a3a07380739753954387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_18_gram1302_run0 : Option (Grid 12) := box27686_18_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1302_run0_eq : (box27686_18_gram1301_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b660529671867197315031984086b996b898b65273817380735073975395439143967186716471547153714031984084a743a7617587a380a3a07380739753954387a175a154a1a471a3717621)) = box27686_18_gram1302_run0 := by decide +kernel

private def box27686_18_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1302_run0.bind (run row27686Orientation.signs 12 0x6431649063b996b8b39898b6605296718671973150319840))).map Grid.toRows)
private def box27686_18_gram1302_run32 : Option (Grid 12) := box27686_18_gram1302_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1302_run32_eq : (box27686_18_gram1302_run0.bind (run row27686Orientation.signs 12 0x6431649063b996b8b39898b6605296718671973150319840)) = box27686_18_gram1302_run32 := by decide +kernel

private theorem box27686_18_gram1302_run : box27686_18_gram1301_left.bind (run row27686Orientation.signs 44 0x6431649063b996b8b39898b660529671867197315031984086b996b898b65273817380735073975395439143967186716471547153714031984084a743a7617587a380a3a07380739753954387a175a154a1a471a3717621) = box27686_18_gram1302_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x6431649063b996b8b39898b660529671867197315031984086b996b898b65273817380735073975395439143967186716471547153714031984084a743a7617587a380a3a07380739753954387a175a154a1a471a3717621 box27686_18_gram1302_run0_eq (box27686_18_gram1302_run32_eq)

def box27686_18_gram1302 : Tree 12 := .close 44 0x6431649063b996b8b39898b660529671867197315031984086b996b898b65273817380735073975395439143967186716471547153714031984084a743a7617587a380a3a07380739753954387a175a154a1a471a3717621
private theorem box27686_18_gram1302_checked : box27686_18_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1301_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1302_run (by decide +kernel)

private def box27686_18_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1301_right.bind (run row27686Orientation.signs 12 0x82738173217332a0617587a3a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1303_run0 : Option (Grid 12) := box27686_18_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1303_run0_eq : (box27686_18_gram1301_right.bind (run row27686Orientation.signs 12 0x82738173217332a0617587a3a273a07387a175a1a471a371)) = box27686_18_gram1303_run0 := by decide +kernel

private theorem box27686_18_gram1303_run : box27686_18_gram1301_right.bind (run row27686Orientation.signs 12 0x82738173217332a0617587a3a273a07387a175a1a471a371) = box27686_18_gram1303_run0 :=
  box27686_18_gram1303_run0_eq

private def box27686_18_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1303_run0 0 0 3 7 (58436791269316) false).map Grid.toRows)
private def box27686_18_gram1303_left : Option (Grid 12) := box27686_18_gram1303_leftRows.map Grid.ofRows
private theorem box27686_18_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1303_run0 0 0 3 7 (58436791269316) false = box27686_18_gram1303_left := by decide +kernel

private def box27686_18_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1303_run0 0 0 3 7 (58436791269316) true).map Grid.toRows)
private def box27686_18_gram1303_right : Option (Grid 12) := box27686_18_gram1303_rightRows.map Grid.ofRows
private theorem box27686_18_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1303_run0 0 0 3 7 (58436791269316) true = box27686_18_gram1303_right := by decide +kernel

private def box27686_18_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1303_left.bind (run row27686Orientation.signs 29 0x81628132826186b996b898b68273817321739671973186219840321084a7617587a382a3a2738173217380739143a37143718261703186217621))).map Grid.toRows)
private def box27686_18_gram1304_run0 : Option (Grid 12) := box27686_18_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1304_run0_eq : (box27686_18_gram1303_left.bind (run row27686Orientation.signs 29 0x81628132826186b996b898b68273817321739671973186219840321084a7617587a382a3a2738173217380739143a37143718261703186217621)) = box27686_18_gram1304_run0 := by decide +kernel

private theorem box27686_18_gram1304_run : box27686_18_gram1303_left.bind (run row27686Orientation.signs 29 0x81628132826186b996b898b68273817321739671973186219840321084a7617587a382a3a2738173217380739143a37143718261703186217621) = box27686_18_gram1304_run0 :=
  box27686_18_gram1304_run0_eq

def box27686_18_gram1304 : Tree 12 := .close 29 0x81628132826186b996b898b68273817321739671973186219840321084a7617587a382a3a2738173217380739143a37143718261703186217621
private theorem box27686_18_gram1304_checked : box27686_18_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1303_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1304_run (by decide +kernel)

private def box27686_18_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1303_right.bind (run row27686Orientation.signs 31 0x826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a27381732173a07380739143a072a37143718261703186217621))).map Grid.toRows)
private def box27686_18_gram1305_run0 : Option (Grid 12) := box27686_18_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1305_run0_eq : (box27686_18_gram1303_right.bind (run row27686Orientation.signs 31 0x826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a27381732173a07380739143a072a37143718261703186217621)) = box27686_18_gram1305_run0 := by decide +kernel

private theorem box27686_18_gram1305_run : box27686_18_gram1303_right.bind (run row27686Orientation.signs 31 0x826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a27381732173a07380739143a072a37143718261703186217621) = box27686_18_gram1305_run0 :=
  box27686_18_gram1305_run0_eq

def box27686_18_gram1305 : Tree 12 := .close 31 0x826186b996b898b66175827381732173967197318621762132a0984084a7617587a382a3a27381732173a07380739143a072a37143718261703186217621
private theorem box27686_18_gram1305_checked : box27686_18_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1303_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1305_run (by decide +kernel)

def box27686_18_gram1303 : Tree 12 := .split 12 0x82738173217332a0617587a3a273a07387a175a1a471a371 3 7 (58436791269316) box27686_18_gram1304 box27686_18_gram1305
private theorem box27686_18_gram1303_checked : box27686_18_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1301_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1303_run box27686_18_gram1303_left_eq box27686_18_gram1303_right_eq box27686_18_gram1304_checked box27686_18_gram1305_checked

def box27686_18_gram1301 : Tree 12 := .split 33 0x61752173762132106175762161a5217376539731a6219140321061a59574a2732173a653635254715371403197403210527321739143a07275a1a371537143717031 1 10 (126678450561650) box27686_18_gram1302 box27686_18_gram1303
private theorem box27686_18_gram1301_checked : box27686_18_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1300_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1301_run box27686_18_gram1301_left_eq box27686_18_gram1301_right_eq box27686_18_gram1302_checked box27686_18_gram1303_checked

private def box27686_18_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1300_right.bind (run row27686Orientation.signs 22 0x76212130321061757621213032106152403197402130321043a752732173765363525471a371537143717031))).map Grid.toRows)
private def box27686_18_gram1306_run0 : Option (Grid 12) := box27686_18_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1306_run0_eq : (box27686_18_gram1300_right.bind (run row27686Orientation.signs 22 0x76212130321061757621213032106152403197402130321043a752732173765363525471a371537143717031)) = box27686_18_gram1306_run0 := by decide +kernel

private theorem box27686_18_gram1306_run : box27686_18_gram1300_right.bind (run row27686Orientation.signs 22 0x76212130321061757621213032106152403197402130321043a752732173765363525471a371537143717031) = box27686_18_gram1306_run0 :=
  box27686_18_gram1306_run0_eq

private def box27686_18_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1306_run0 0 0 1 10 (126678450561650) false).map Grid.toRows)
private def box27686_18_gram1306_left : Option (Grid 12) := box27686_18_gram1306_leftRows.map Grid.ofRows
private theorem box27686_18_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1306_run0 0 0 1 10 (126678450561650) false = box27686_18_gram1306_left := by decide +kernel

private def box27686_18_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1306_run0 0 0 1 10 (126678450561650) true).map Grid.toRows)
private def box27686_18_gram1306_right : Option (Grid 12) := box27686_18_gram1306_rightRows.map Grid.ofRows
private theorem box27686_18_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1306_run0 0 0 1 10 (126678450561650) true = box27686_18_gram1306_right := by decide +kernel

private def box27686_18_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1306_left.bind (run row27686Orientation.signs 30 0x7632763163b996b8b39898b68671984096b884a798b6817387a186719840964064758173807364a1a6716471602184a7617587a387a175a154a1a371))).map Grid.toRows)
private def box27686_18_gram1307_run0 : Option (Grid 12) := box27686_18_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1307_run0_eq : (box27686_18_gram1306_left.bind (run row27686Orientation.signs 30 0x7632763163b996b8b39898b68671984096b884a798b6817387a186719840964064758173807364a1a6716471602184a7617587a387a175a154a1a371)) = box27686_18_gram1307_run0 := by decide +kernel

private theorem box27686_18_gram1307_run : box27686_18_gram1306_left.bind (run row27686Orientation.signs 30 0x7632763163b996b8b39898b68671984096b884a798b6817387a186719840964064758173807364a1a6716471602184a7617587a387a175a154a1a371) = box27686_18_gram1307_run0 :=
  box27686_18_gram1307_run0_eq

def box27686_18_gram1307 : Tree 12 := .close 30 0x7632763163b996b8b39898b68671984096b884a798b6817387a186719840964064758173807364a1a6716471602184a7617587a387a175a154a1a371
private theorem box27686_18_gram1307_checked : box27686_18_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1306_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1307_run (by decide +kernel)

private def box27686_18_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1306_right.bind (run row27686Orientation.signs 13 0x53715341403143a76175957487a3a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram1308_run0 : Option (Grid 12) := box27686_18_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1308_run0_eq : (box27686_18_gram1306_right.bind (run row27686Orientation.signs 13 0x53715341403143a76175957487a3a27387a175a154a1a471a371)) = box27686_18_gram1308_run0 := by decide +kernel

private theorem box27686_18_gram1308_run : box27686_18_gram1306_right.bind (run row27686Orientation.signs 13 0x53715341403143a76175957487a3a27387a175a154a1a471a371) = box27686_18_gram1308_run0 :=
  box27686_18_gram1308_run0_eq

private def box27686_18_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1308_run0 0 0 3 7 (58436791269316) false).map Grid.toRows)
private def box27686_18_gram1308_left : Option (Grid 12) := box27686_18_gram1308_leftRows.map Grid.ofRows
private theorem box27686_18_gram1308_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1308_run0 0 0 3 7 (58436791269316) false = box27686_18_gram1308_left := by decide +kernel

private def box27686_18_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1308_run0 0 0 3 7 (58436791269316) true).map Grid.toRows)
private def box27686_18_gram1308_right : Option (Grid 12) := box27686_18_gram1308_rightRows.map Grid.ofRows
private theorem box27686_18_gram1308_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1308_run0 0 0 3 7 (58436791269316) true = box27686_18_gram1308_right := by decide +kernel

private def box27686_18_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1308_left.bind (run row27686Orientation.signs 32 0x7032326163b996b8b39898b69671867197317621984021303210617590a38173807397539543914340317621a9402130321084a743a787a32173a073a072a3717031))).map Grid.toRows)
private def box27686_18_gram1309_run0 : Option (Grid 12) := box27686_18_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1309_run0_eq : (box27686_18_gram1308_left.bind (run row27686Orientation.signs 32 0x7032326163b996b8b39898b69671867197317621984021303210617590a38173807397539543914340317621a9402130321084a743a787a32173a073a072a3717031)) = box27686_18_gram1309_run0 := by decide +kernel

private def box27686_18_gram1309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1309_run0.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_18_gram1309_run32 : Option (Grid 12) := box27686_18_gram1309_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1309_run32_eq : (box27686_18_gram1309_run0.bind (run row27686Orientation.signs 1 0x7032)) = box27686_18_gram1309_run32 := by decide +kernel

private theorem box27686_18_gram1309_run : box27686_18_gram1308_left.bind (run row27686Orientation.signs 33 0x7032326163b996b8b39898b69671867197317621984021303210617590a38173807397539543914340317621a9402130321084a743a787a32173a073a072a3717031) = box27686_18_gram1309_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7032326163b996b8b39898b69671867197317621984021303210617590a38173807397539543914340317621a9402130321084a743a787a32173a073a072a3717031 box27686_18_gram1309_run0_eq (box27686_18_gram1309_run32_eq)

def box27686_18_gram1309 : Tree 12 := .close 33 0x7032326163b996b8b39898b69671867197317621984021303210617590a38173807397539543914340317621a9402130321084a743a787a32173a073a072a3717031
private theorem box27686_18_gram1309_checked : box27686_18_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1308_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1309_run (by decide +kernel)

private def box27686_18_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1308_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398a2a382a3729671867182619731762192a032a0a94086b996b898b6617587a392a382a390a3a273827381732173a073975395439143a372a07287a196718671534197314031762132a0a940984084a743a787a380a3a27381732173a0738073975395439143a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1310_run0 : Option (Grid 12) := box27686_18_gram1310_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1310_run0_eq : (box27686_18_gram1308_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a398a2a382a3729671867182619731762192a032a0a94086b996b898b6617587a392a382a390a3a273827381732173a073975395439143a372a07287a196718671534197314031762132a0a940984084a743a787a380a3a27381732173a0738073975395439143a072a37143717031)) = box27686_18_gram1310_run0 := by decide +kernel

private def box27686_18_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1310_run0.bind (run row27686Orientation.signs 28 0x63b8b39898b6637575a398a2a382a3729671867182619731762192a032a0a94086b996b898b6617587a392a382a390a3a273827381732173))).map Grid.toRows)
private def box27686_18_gram1310_run32 : Option (Grid 12) := box27686_18_gram1310_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1310_run32_eq : (box27686_18_gram1310_run0.bind (run row27686Orientation.signs 28 0x63b8b39898b6637575a398a2a382a3729671867182619731762192a032a0a94086b996b898b6617587a392a382a390a3a273827381732173)) = box27686_18_gram1310_run32 := by decide +kernel

private theorem box27686_18_gram1310_run : box27686_18_gram1308_right.bind (run row27686Orientation.signs 60 0x63b8b39898b6637575a398a2a382a3729671867182619731762192a032a0a94086b996b898b6617587a392a382a390a3a273827381732173a073975395439143a372a07287a196718671534197314031762132a0a940984084a743a787a380a3a27381732173a0738073975395439143a072a37143717031) = box27686_18_gram1310_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63b8b39898b6637575a398a2a382a3729671867182619731762192a032a0a94086b996b898b6617587a392a382a390a3a273827381732173a073975395439143a372a07287a196718671534197314031762132a0a940984084a743a787a380a3a27381732173a0738073975395439143a072a37143717031 box27686_18_gram1310_run0_eq (box27686_18_gram1310_run32_eq)

def box27686_18_gram1310 : Tree 12 := .close 60 0x63b8b39898b6637575a398a2a382a3729671867182619731762192a032a0a94086b996b898b6617587a392a382a390a3a273827381732173a073975395439143a372a07287a196718671534197314031762132a0a940984084a743a787a380a3a27381732173a0738073975395439143a072a37143717031
private theorem box27686_18_gram1310_checked : box27686_18_gram1310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1308_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1310_run (by decide +kernel)

def box27686_18_gram1308 : Tree 12 := .split 13 0x53715341403143a76175957487a3a27387a175a154a1a471a371 3 7 (58436791269316) box27686_18_gram1309 box27686_18_gram1310
private theorem box27686_18_gram1308_checked : box27686_18_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1306_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1308_run box27686_18_gram1308_left_eq box27686_18_gram1308_right_eq box27686_18_gram1309_checked box27686_18_gram1310_checked

def box27686_18_gram1306 : Tree 12 := .split 22 0x76212130321061757621213032106152403197402130321043a752732173765363525471a371537143717031 1 10 (126678450561650) box27686_18_gram1307 box27686_18_gram1308
private theorem box27686_18_gram1306_checked : box27686_18_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1300_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1306_run box27686_18_gram1306_left_eq box27686_18_gram1306_right_eq box27686_18_gram1307_checked box27686_18_gram1308_checked

def box27686_18_gram1300 : Tree 12 := .split 7 0x321052732130321043a72173a371 1 7 (-34816164198943) box27686_18_gram1301 box27686_18_gram1306
private theorem box27686_18_gram1300_checked : box27686_18_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1288_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1300_run box27686_18_gram1300_left_eq box27686_18_gram1300_right_eq box27686_18_gram1301_checked box27686_18_gram1306_checked

def box27686_18_gram1288 : Tree 12 := .split 8 0x637253713210217375a1a47121303210 3 7 (52482361949914) box27686_18_gram1289 box27686_18_gram1300
theorem box27686_18_gram1288_checked : box27686_18_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1287_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1288_run box27686_18_gram1288_left_eq box27686_18_gram1288_right_eq box27686_18_gram1289_checked box27686_18_gram1300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
