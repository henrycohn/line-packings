module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1354_right.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_16_gram1388_run0 : Option (Grid 12) := box27686_16_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1388_run0_eq : (box27686_16_gram1354_right.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_16_gram1388_run0 := by decide +kernel

private theorem box27686_16_gram1388_run : box27686_16_gram1354_right.bind (run row27686Orientation.signs 2 0x43717031) = box27686_16_gram1388_run0 :=
  box27686_16_gram1388_run0_eq

private def box27686_16_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1388_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram1388_left : Option (Grid 12) := box27686_16_gram1388_leftRows.map Grid.ofRows
private theorem box27686_16_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1388_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1388_left := by decide +kernel

private def box27686_16_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1388_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram1388_right : Option (Grid 12) := box27686_16_gram1388_rightRows.map Grid.ofRows
private theorem box27686_16_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1388_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1388_right := by decide +kernel

private theorem box27686_16_gram1389_run : box27686_16_gram1388_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1388_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1388_left

private def box27686_16_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1388_left 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram1389_left : Option (Grid 12) := box27686_16_gram1389_leftRows.map Grid.ofRows
private theorem box27686_16_gram1389_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1388_left 0 0 3 7 (99490919982621) false = box27686_16_gram1389_left := by decide +kernel

private def box27686_16_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1388_left 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram1389_right : Option (Grid 12) := box27686_16_gram1389_rightRows.map Grid.ofRows
private theorem box27686_16_gram1389_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1388_left 0 0 3 7 (99490919982621) true = box27686_16_gram1389_right := by decide +kernel

private def box27686_16_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1389_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_16_gram1390_run0 : Option (Grid 12) := box27686_16_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1390_run0_eq : (box27686_16_gram1389_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_16_gram1390_run0 := by decide +kernel

private theorem box27686_16_gram1390_run : box27686_16_gram1389_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_16_gram1390_run0 :=
  box27686_16_gram1390_run0_eq

private def box27686_16_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1390_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1390_left : Option (Grid 12) := box27686_16_gram1390_leftRows.map Grid.ofRows
private theorem box27686_16_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1390_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1390_left := by decide +kernel

private def box27686_16_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1390_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1390_right : Option (Grid 12) := box27686_16_gram1390_rightRows.map Grid.ofRows
private theorem box27686_16_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1390_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1390_right := by decide +kernel

private def box27686_16_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1390_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_16_gram1391_run0 : Option (Grid 12) := box27686_16_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1391_run0_eq : (box27686_16_gram1390_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_16_gram1391_run0 := by decide +kernel

private theorem box27686_16_gram1391_run : box27686_16_gram1390_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_16_gram1391_run0 :=
  box27686_16_gram1391_run0_eq

private def box27686_16_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1391_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1391_left : Option (Grid 12) := box27686_16_gram1391_leftRows.map Grid.ofRows
private theorem box27686_16_gram1391_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1391_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1391_left := by decide +kernel

private def box27686_16_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1391_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1391_right : Option (Grid 12) := box27686_16_gram1391_rightRows.map Grid.ofRows
private theorem box27686_16_gram1391_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1391_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1391_right := by decide +kernel

private def box27686_16_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1391_left.bind (run row27686Orientation.signs 12 0x984084a08073403184a743a787a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram1392_run0 : Option (Grid 12) := box27686_16_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1392_run0_eq : (box27686_16_gram1391_left.bind (run row27686Orientation.signs 12 0x984084a08073403184a743a787a3a07375a154a1a471a371)) = box27686_16_gram1392_run0 := by decide +kernel

private theorem box27686_16_gram1392_run : box27686_16_gram1391_left.bind (run row27686Orientation.signs 12 0x984084a08073403184a743a787a3a07375a154a1a471a371) = box27686_16_gram1392_run0 :=
  box27686_16_gram1392_run0_eq

private def box27686_16_gram1392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1392_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram1392_left : Option (Grid 12) := box27686_16_gram1392_leftRows.map Grid.ofRows
private theorem box27686_16_gram1392_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1392_run0 0 0 3 7 (93522188406797) false = box27686_16_gram1392_left := by decide +kernel

private def box27686_16_gram1392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1392_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram1392_right : Option (Grid 12) := box27686_16_gram1392_rightRows.map Grid.ofRows
private theorem box27686_16_gram1392_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1392_run0 0 0 3 7 (93522188406797) true = box27686_16_gram1392_right := by decide +kernel

private def box27686_16_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1392_left.bind (run row27686Orientation.signs 32 0x8621213086b996b898b6967586756175957195418621762182a032a09840213021a761a597838573a273827380739753a65376539143635287a185719541403184a03270632043a732a787a3849381935273a0739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1393_run0 : Option (Grid 12) := box27686_16_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1393_run0_eq : (box27686_16_gram1392_left.bind (run row27686Orientation.signs 32 0x8621213086b996b898b6967586756175957195418621762182a032a09840213021a761a597838573a273827380739753a65376539143635287a185719541403184a03270632043a732a787a3849381935273a0739143a0726072a3715371437170313270)) = box27686_16_gram1393_run0 := by decide +kernel

private def box27686_16_gram1393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1393_run0.bind (run row27686Orientation.signs 18 0x8621213086b996b898b6967586756175957195418621762182a032a09840213021a761a5))).map Grid.toRows)
private def box27686_16_gram1393_run32 : Option (Grid 12) := box27686_16_gram1393_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1393_run32_eq : (box27686_16_gram1393_run0.bind (run row27686Orientation.signs 18 0x8621213086b996b898b6967586756175957195418621762182a032a09840213021a761a5)) = box27686_16_gram1393_run32 := by decide +kernel

private theorem box27686_16_gram1393_run : box27686_16_gram1392_left.bind (run row27686Orientation.signs 50 0x8621213086b996b898b6967586756175957195418621762182a032a09840213021a761a597838573a273827380739753a65376539143635287a185719541403184a03270632043a732a787a3849381935273a0739143a0726072a3715371437170313270) = box27686_16_gram1393_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8621213086b996b898b6967586756175957195418621762182a032a09840213021a761a597838573a273827380739753a65376539143635287a185719541403184a03270632043a732a787a3849381935273a0739143a0726072a3715371437170313270 box27686_16_gram1393_run0_eq (box27686_16_gram1393_run32_eq)

def box27686_16_gram1393 : Tree 12 := .close 50 0x8621213086b996b898b6967586756175957195418621762182a032a09840213021a761a597838573a273827380739753a65376539143635287a185719541403184a03270632043a732a787a3849381935273a0739143a0726072a3715371437170313270
private theorem box27686_16_gram1393_checked : box27686_16_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1392_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1393_run (by decide +kernel)

private def box27686_16_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1392_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978395718621762182a0984061a5975376539541a62184a02130632021a784938193a273827380739143615252a140313270213043a732a721a787a3a2735273a073a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1394_run0 : Option (Grid 12) := box27686_16_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1394_run0_eq : (box27686_16_gram1392_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978395718621762182a0984061a5975376539541a62184a02130632021a784938193a273827380739143615252a140313270213043a732a721a787a3a2735273a073a0726072a3715371437170313270)) = box27686_16_gram1394_run0 := by decide +kernel

private def box27686_16_gram1394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1394_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696756375978395718621762182a0984061a59753))).map Grid.toRows)
private def box27686_16_gram1394_run32 : Option (Grid 12) := box27686_16_gram1394_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1394_run32_eq : (box27686_16_gram1394_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b696756375978395718621762182a0984061a59753)) = box27686_16_gram1394_run32 := by decide +kernel

private theorem box27686_16_gram1394_run : box27686_16_gram1392_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b696756375978395718621762182a0984061a5975376539541a62184a02130632021a784938193a273827380739143615252a140313270213043a732a721a787a3a2735273a073a0726072a3715371437170313270) = box27686_16_gram1394_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b696756375978395718621762182a0984061a5975376539541a62184a02130632021a784938193a273827380739143615252a140313270213043a732a721a787a3a2735273a073a0726072a3715371437170313270 box27686_16_gram1394_run0_eq (box27686_16_gram1394_run32_eq)

def box27686_16_gram1394 : Tree 12 := .close 46 0x63b996b8b39898b696756375978395718621762182a0984061a5975376539541a62184a02130632021a784938193a273827380739143615252a140313270213043a732a721a787a3a2735273a073a0726072a3715371437170313270
private theorem box27686_16_gram1394_checked : box27686_16_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1392_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1394_run (by decide +kernel)

def box27686_16_gram1392 : Tree 12 := .split 12 0x984084a08073403184a743a787a3a07375a154a1a471a371 3 7 (93522188406797) box27686_16_gram1393 box27686_16_gram1394
private theorem box27686_16_gram1392_checked : box27686_16_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1391_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1392_run box27686_16_gram1392_left_eq box27686_16_gram1392_right_eq box27686_16_gram1393_checked box27686_16_gram1394_checked

private def box27686_16_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1391_right.bind (run row27686Orientation.signs 32 0x2186617582a3a273a3728671a2717621a3212130321021a761a587a3a2738273a372a271a621a3212130321021a76152a2715271213032a721a7a27375a1a371))).map Grid.toRows)
private def box27686_16_gram1395_run0 : Option (Grid 12) := box27686_16_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1395_run0_eq : (box27686_16_gram1391_right.bind (run row27686Orientation.signs 32 0x2186617582a3a273a3728671a2717621a3212130321021a761a587a3a2738273a372a271a621a3212130321021a76152a2715271213032a721a7a27375a1a371)) = box27686_16_gram1395_run0 := by decide +kernel

private theorem box27686_16_gram1395_run : box27686_16_gram1391_right.bind (run row27686Orientation.signs 32 0x2186617582a3a273a3728671a2717621a3212130321021a761a587a3a2738273a372a271a621a3212130321021a76152a2715271213032a721a7a27375a1a371) = box27686_16_gram1395_run0 :=
  box27686_16_gram1395_run0_eq

def box27686_16_gram1395 : Tree 12 := .close 32 0x2186617582a3a273a3728671a2717621a3212130321021a761a587a3a2738273a372a271a621a3212130321021a76152a2715271213032a721a7a27375a1a371
private theorem box27686_16_gram1395_checked : box27686_16_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1391_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1395_run (by decide +kernel)

def box27686_16_gram1391 : Tree 12 := .split 2 0x32707031 1 10 (126123127244601) box27686_16_gram1392 box27686_16_gram1395
private theorem box27686_16_gram1391_checked : box27686_16_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1390_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1391_run box27686_16_gram1391_left_eq box27686_16_gram1391_right_eq box27686_16_gram1392_checked box27686_16_gram1395_checked

private def box27686_16_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1390_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653a37221306320321021a7a273a372a27132a097402130321021a7a273537140313270213084a743a732a7a0739143a072607287a175a1a471a371437197317031))).map Grid.toRows)
private def box27686_16_gram1396_run0 : Option (Grid 12) := box27686_16_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1396_run0_eq : (box27686_16_gram1390_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653a37221306320321021a7a273a372a27132a097402130321021a7a273537140313270213084a743a732a7a0739143a072607287a175a1a471a371437197317031)) = box27686_16_gram1396_run0 := by decide +kernel

private def box27686_16_gram1396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1396_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653))).map Grid.toRows)
private def box27686_16_gram1396_run32 : Option (Grid 12) := box27686_16_gram1396_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1396_run32_eq : (box27686_16_gram1396_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653)) = box27686_16_gram1396_run32 := by decide +kernel

private def box27686_16_gram1396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1396_run32.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a5))).map Grid.toRows)
private def box27686_16_gram1396_run64 : Option (Grid 12) := box27686_16_gram1396_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1396_run64_eq : (box27686_16_gram1396_run32.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a5)) = box27686_16_gram1396_run64 := by decide +kernel

private theorem box27686_16_gram1396_run : box27686_16_gram1390_right.bind (run row27686Orientation.signs 87 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653a37221306320321021a7a273a372a27132a097402130321021a7a273537140313270213084a743a732a7a0739143a072607287a175a1a471a371437197317031) = box27686_16_gram1396_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653a37221306320321021a7a273a372a27132a097402130321021a7a273537140313270213084a743a732a7a0739143a072607287a175a1a471a371437197317031 box27686_16_gram1396_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653 box27686_16_gram1396_run32_eq (box27686_16_gram1396_run64_eq))

def box27686_16_gram1396 : Tree 12 := .close 87 0x63b996b8b39898b69671867163717621984096b8617587a381738073a3728671762184a098402130321021a761a587a3a27381738073a372a62184a02130321021a761a587a3a273a0738073a653a372635221306320321021a787a3a2735273a37260722130321021a7a2737653a37221306320321021a7a273a372a27132a097402130321021a7a273537140313270213084a743a732a7a0739143a072607287a175a1a471a371437197317031
private theorem box27686_16_gram1396_checked : box27686_16_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1390_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1396_run (by decide +kernel)

def box27686_16_gram1390 : Tree 12 := .split 2 0x32707031 1 7 (-33774600269927) box27686_16_gram1391 box27686_16_gram1396
private theorem box27686_16_gram1390_checked : box27686_16_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1389_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1390_run box27686_16_gram1390_left_eq box27686_16_gram1390_right_eq box27686_16_gram1391_checked box27686_16_gram1396_checked

private def box27686_16_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1389_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_16_gram1397_run0 : Option (Grid 12) := box27686_16_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1397_run0_eq : (box27686_16_gram1389_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_16_gram1397_run0 := by decide +kernel

private theorem box27686_16_gram1397_run : box27686_16_gram1389_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_16_gram1397_run0 :=
  box27686_16_gram1397_run0_eq

private def box27686_16_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1397_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1397_left : Option (Grid 12) := box27686_16_gram1397_leftRows.map Grid.ofRows
private theorem box27686_16_gram1397_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1397_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1397_left := by decide +kernel

private def box27686_16_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1397_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1397_right : Option (Grid 12) := box27686_16_gram1397_rightRows.map Grid.ofRows
private theorem box27686_16_gram1397_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1397_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1397_right := by decide +kernel

private def box27686_16_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1397_left.bind (run row27686Orientation.signs 31 0x21a7a2712130321021a7a2712130321021a7a27121a7a27121a7a27121a7a271213043714031327084a743a732a787a3a0726072a471a371437197317031))).map Grid.toRows)
private def box27686_16_gram1398_run0 : Option (Grid 12) := box27686_16_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1398_run0_eq : (box27686_16_gram1397_left.bind (run row27686Orientation.signs 31 0x21a7a2712130321021a7a2712130321021a7a27121a7a27121a7a27121a7a271213043714031327084a743a732a787a3a0726072a471a371437197317031)) = box27686_16_gram1398_run0 := by decide +kernel

private theorem box27686_16_gram1398_run : box27686_16_gram1397_left.bind (run row27686Orientation.signs 31 0x21a7a2712130321021a7a2712130321021a7a27121a7a27121a7a27121a7a271213043714031327084a743a732a787a3a0726072a471a371437197317031) = box27686_16_gram1398_run0 :=
  box27686_16_gram1398_run0_eq

private def box27686_16_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1398_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1398_left : Option (Grid 12) := box27686_16_gram1398_leftRows.map Grid.ofRows
private theorem box27686_16_gram1398_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1398_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1398_left := by decide +kernel

private def box27686_16_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1398_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1398_right : Option (Grid 12) := box27686_16_gram1398_rightRows.map Grid.ofRows
private theorem box27686_16_gram1398_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1398_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1398_right := by decide +kernel

private def box27686_16_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1398_left.bind (run row27686Orientation.signs 32 0xa382a372a2718261862182a02130321086b921a79675617597539571a27195417621984097402130321021a761a584938073914376a254715371a2714031a62198a084a0a94021306120321043a721a787a3a073807387a175a1a471a371a27121303210))).map Grid.toRows)
private def box27686_16_gram1399_run0 : Option (Grid 12) := box27686_16_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1399_run0_eq : (box27686_16_gram1398_left.bind (run row27686Orientation.signs 32 0xa382a372a2718261862182a02130321086b921a79675617597539571a27195417621984097402130321021a761a584938073914376a254715371a2714031a62198a084a0a94021306120321043a721a787a3a073807387a175a1a471a371a27121303210)) = box27686_16_gram1399_run0 := by decide +kernel

private def box27686_16_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1399_run0.bind (run row27686Orientation.signs 18 0xa382a372a2718261862182a02130321086b921a79675617597539571a271954176219840))).map Grid.toRows)
private def box27686_16_gram1399_run32 : Option (Grid 12) := box27686_16_gram1399_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1399_run32_eq : (box27686_16_gram1399_run0.bind (run row27686Orientation.signs 18 0xa382a372a2718261862182a02130321086b921a79675617597539571a271954176219840)) = box27686_16_gram1399_run32 := by decide +kernel

private theorem box27686_16_gram1399_run : box27686_16_gram1398_left.bind (run row27686Orientation.signs 50 0xa382a372a2718261862182a02130321086b921a79675617597539571a27195417621984097402130321021a761a584938073914376a254715371a2714031a62198a084a0a94021306120321043a721a787a3a073807387a175a1a471a371a27121303210) = box27686_16_gram1399_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa382a372a2718261862182a02130321086b921a79675617597539571a27195417621984097402130321021a761a584938073914376a254715371a2714031a62198a084a0a94021306120321043a721a787a3a073807387a175a1a471a371a27121303210 box27686_16_gram1399_run0_eq (box27686_16_gram1399_run32_eq)

def box27686_16_gram1399 : Tree 12 := .close 50 0xa382a372a2718261862182a02130321086b921a79675617597539571a27195417621984097402130321021a761a584938073914376a254715371a2714031a62198a084a0a94021306120321043a721a787a3a073807387a175a1a471a371a27121303210
private theorem box27686_16_gram1399_checked : box27686_16_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1398_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1399_run (by decide +kernel)

private def box27686_16_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1398_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_16_gram1400_run0 : Option (Grid 12) := box27686_16_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1400_run0_eq : (box27686_16_gram1398_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_16_gram1400_run0 := by decide +kernel

private theorem box27686_16_gram1400_run : box27686_16_gram1398_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_16_gram1400_run0 :=
  box27686_16_gram1400_run0_eq

def box27686_16_gram1400 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_16_gram1400_checked : box27686_16_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1398_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1400_run (by decide +kernel)

def box27686_16_gram1398 : Tree 12 := .split 31 0x21a7a2712130321021a7a2712130321021a7a27121a7a27121a7a27121a7a271213043714031327084a743a732a787a3a0726072a471a371437197317031 1 10 (126123127244601) box27686_16_gram1399 box27686_16_gram1400
private theorem box27686_16_gram1398_checked : box27686_16_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1397_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1398_run box27686_16_gram1398_left_eq box27686_16_gram1398_right_eq box27686_16_gram1399_checked box27686_16_gram1400_checked

private def box27686_16_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1397_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_16_gram1401_run0 : Option (Grid 12) := box27686_16_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1401_run0_eq : (box27686_16_gram1397_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_16_gram1401_run0 := by decide +kernel

private theorem box27686_16_gram1401_run : box27686_16_gram1397_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_16_gram1401_run0 :=
  box27686_16_gram1401_run0_eq

def box27686_16_gram1401 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_16_gram1401_checked : box27686_16_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1397_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1401_run (by decide +kernel)

def box27686_16_gram1397 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-33774600269927) box27686_16_gram1398 box27686_16_gram1401
private theorem box27686_16_gram1397_checked : box27686_16_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1389_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1397_run box27686_16_gram1397_left_eq box27686_16_gram1397_right_eq box27686_16_gram1398_checked box27686_16_gram1401_checked

def box27686_16_gram1389 : Tree 12 := .split 0 0x0 3 7 (99490919982621) box27686_16_gram1390 box27686_16_gram1397
private theorem box27686_16_gram1389_checked : box27686_16_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1388_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1389_run box27686_16_gram1389_left_eq box27686_16_gram1389_right_eq box27686_16_gram1390_checked box27686_16_gram1397_checked

private def box27686_16_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1388_right.bind (run row27686Orientation.signs 15 0x2130327070a2a05150315043a27143515341213032a7a27354a1a471a371))).map Grid.toRows)
private def box27686_16_gram1402_run0 : Option (Grid 12) := box27686_16_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1402_run0_eq : (box27686_16_gram1388_right.bind (run row27686Orientation.signs 15 0x2130327070a2a05150315043a27143515341213032a7a27354a1a471a371)) = box27686_16_gram1402_run0 := by decide +kernel

private theorem box27686_16_gram1402_run : box27686_16_gram1388_right.bind (run row27686Orientation.signs 15 0x2130327070a2a05150315043a27143515341213032a7a27354a1a471a371) = box27686_16_gram1402_run0 :=
  box27686_16_gram1402_run0_eq

private def box27686_16_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1402_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram1402_left : Option (Grid 12) := box27686_16_gram1402_leftRows.map Grid.ofRows
private theorem box27686_16_gram1402_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1402_run0 0 0 3 7 (99490919982621) false = box27686_16_gram1402_left := by decide +kernel

private def box27686_16_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1402_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram1402_right : Option (Grid 12) := box27686_16_gram1402_rightRows.map Grid.ofRows
private theorem box27686_16_gram1402_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1402_run0 0 0 3 7 (99490919982621) true = box27686_16_gram1402_right := by decide +kernel

private def box27686_16_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1402_left.bind (run row27686Orientation.signs 13 0x321021a7a273a372a27132712130321032a721a7a273a3713271))).map Grid.toRows)
private def box27686_16_gram1403_run0 : Option (Grid 12) := box27686_16_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1403_run0_eq : (box27686_16_gram1402_left.bind (run row27686Orientation.signs 13 0x321021a7a273a372a27132712130321032a721a7a273a3713271)) = box27686_16_gram1403_run0 := by decide +kernel

private theorem box27686_16_gram1403_run : box27686_16_gram1402_left.bind (run row27686Orientation.signs 13 0x321021a7a273a372a27132712130321032a721a7a273a3713271) = box27686_16_gram1403_run0 :=
  box27686_16_gram1403_run0_eq

def box27686_16_gram1403 : Tree 12 := .close 13 0x321021a7a273a372a27132712130321032a721a7a273a3713271
private theorem box27686_16_gram1403_checked : box27686_16_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1402_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1403_run (by decide +kernel)

private def box27686_16_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1402_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_16_gram1404_run0 : Option (Grid 12) := box27686_16_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1404_run0_eq : (box27686_16_gram1402_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371)) = box27686_16_gram1404_run0 := by decide +kernel

private theorem box27686_16_gram1404_run : box27686_16_gram1402_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371) = box27686_16_gram1404_run0 :=
  box27686_16_gram1404_run0_eq

def box27686_16_gram1404 : Tree 12 := .close 8 0x321021a7a273a3723271213032a7a371
private theorem box27686_16_gram1404_checked : box27686_16_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1402_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1404_run (by decide +kernel)

def box27686_16_gram1402 : Tree 12 := .split 15 0x2130327070a2a05150315043a27143515341213032a7a27354a1a471a371 3 7 (99490919982621) box27686_16_gram1403 box27686_16_gram1404
private theorem box27686_16_gram1402_checked : box27686_16_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1388_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1402_run box27686_16_gram1402_left_eq box27686_16_gram1402_right_eq box27686_16_gram1403_checked box27686_16_gram1404_checked

def box27686_16_gram1388 : Tree 12 := .split 2 0x43717031 1 10 (137666693116435) box27686_16_gram1389 box27686_16_gram1402
theorem box27686_16_gram1388_checked : box27686_16_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1354_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1388_run box27686_16_gram1388_left_eq box27686_16_gram1388_right_eq box27686_16_gram1389_checked box27686_16_gram1402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
