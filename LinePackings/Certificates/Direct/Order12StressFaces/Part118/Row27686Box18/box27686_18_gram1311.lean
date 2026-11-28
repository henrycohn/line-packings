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
private def box27686_18_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1287_right.bind (run row27686Orientation.signs 9 0x53713210a974637275a154a1a47121303210))).map Grid.toRows)
private def box27686_18_gram1311_run0 : Option (Grid 12) := box27686_18_gram1311_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1311_run0_eq : (box27686_18_gram1287_right.bind (run row27686Orientation.signs 9 0x53713210a974637275a154a1a47121303210)) = box27686_18_gram1311_run0 := by decide +kernel

private theorem box27686_18_gram1311_run : box27686_18_gram1287_right.bind (run row27686Orientation.signs 9 0x53713210a974637275a154a1a47121303210) = box27686_18_gram1311_run0 :=
  box27686_18_gram1311_run0_eq

private def box27686_18_gram1311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1311_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram1311_left : Option (Grid 12) := box27686_18_gram1311_leftRows.map Grid.ofRows
private theorem box27686_18_gram1311_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1311_run0 0 0 3 7 (52482361949914) false = box27686_18_gram1311_left := by decide +kernel

private def box27686_18_gram1311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1311_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram1311_right : Option (Grid 12) := box27686_18_gram1311_rightRows.map Grid.ofRows
private theorem box27686_18_gram1311_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1311_run0 0 0 3 7 (52482361949914) true = box27686_18_gram1311_right := by decide +kernel

private def box27686_18_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1311_left.bind (run row27686Orientation.signs 17 0x6451617575a37621321061a5a6537653635240312130321043a752732173a3715371))).map Grid.toRows)
private def box27686_18_gram1312_run0 : Option (Grid 12) := box27686_18_gram1312_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1312_run0_eq : (box27686_18_gram1311_left.bind (run row27686Orientation.signs 17 0x6451617575a37621321061a5a6537653635240312130321043a752732173a3715371)) = box27686_18_gram1312_run0 := by decide +kernel

private theorem box27686_18_gram1312_run : box27686_18_gram1311_left.bind (run row27686Orientation.signs 17 0x6451617575a37621321061a5a6537653635240312130321043a752732173a3715371) = box27686_18_gram1312_run0 :=
  box27686_18_gram1312_run0_eq

private def box27686_18_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1312_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1312_left : Option (Grid 12) := box27686_18_gram1312_leftRows.map Grid.ofRows
private theorem box27686_18_gram1312_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1312_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1312_left := by decide +kernel

private def box27686_18_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1312_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1312_right : Option (Grid 12) := box27686_18_gram1312_rightRows.map Grid.ofRows
private theorem box27686_18_gram1312_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1312_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1312_right := by decide +kernel

private def box27686_18_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1312_left.bind (run row27686Orientation.signs 19 0x762132a0a9402130a273827321735371403132a087a375a3a273a0739143a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1313_run0 : Option (Grid 12) := box27686_18_gram1313_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1313_run0_eq : (box27686_18_gram1312_left.bind (run row27686Orientation.signs 19 0x762132a0a9402130a273827321735371403132a087a375a3a273a0739143a072a37143717031)) = box27686_18_gram1313_run0 := by decide +kernel

private theorem box27686_18_gram1313_run : box27686_18_gram1312_left.bind (run row27686Orientation.signs 19 0x762132a0a9402130a273827321735371403132a087a375a3a273a0739143a072a37143717031) = box27686_18_gram1313_run0 :=
  box27686_18_gram1313_run0_eq

private def box27686_18_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1313_run0 0 0 1 10 (149420420568664) false).map Grid.toRows)
private def box27686_18_gram1313_left : Option (Grid 12) := box27686_18_gram1313_leftRows.map Grid.ofRows
private theorem box27686_18_gram1313_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1313_run0 0 0 1 10 (149420420568664) false = box27686_18_gram1313_left := by decide +kernel

private def box27686_18_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1313_run0 0 0 1 10 (149420420568664) true).map Grid.toRows)
private def box27686_18_gram1313_right : Option (Grid 12) := box27686_18_gram1313_rightRows.map Grid.ofRows
private theorem box27686_18_gram1313_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1313_run0 0 0 1 10 (149420420568664) true = box27686_18_gram1313_right := by decide +kernel

private def box27686_18_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1313_left.bind (run row27686Orientation.signs 4 0x213087a175a1a471))).map Grid.toRows)
private def box27686_18_gram1314_run0 : Option (Grid 12) := box27686_18_gram1314_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1314_run0_eq : (box27686_18_gram1313_left.bind (run row27686Orientation.signs 4 0x213087a175a1a471)) = box27686_18_gram1314_run0 := by decide +kernel

private theorem box27686_18_gram1314_run : box27686_18_gram1313_left.bind (run row27686Orientation.signs 4 0x213087a175a1a471) = box27686_18_gram1314_run0 :=
  box27686_18_gram1314_run0_eq

private def box27686_18_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1314_run0 0 0 3 7 (46527932630512) false).map Grid.toRows)
private def box27686_18_gram1314_left : Option (Grid 12) := box27686_18_gram1314_leftRows.map Grid.ofRows
private theorem box27686_18_gram1314_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1314_run0 0 0 3 7 (46527932630512) false = box27686_18_gram1314_left := by decide +kernel

private def box27686_18_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1314_run0 0 0 3 7 (46527932630512) true).map Grid.toRows)
private def box27686_18_gram1314_right : Option (Grid 12) := box27686_18_gram1314_rightRows.map Grid.ofRows
private theorem box27686_18_gram1314_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1314_run0 0 0 3 7 (46527932630512) true = box27686_18_gram1314_right := by decide +kernel

private def box27686_18_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1314_left.bind (run row27686Orientation.signs 32 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a94091406175957475a390a38573a273827381732173507382a1537197314031762132a0a9402130321087a375a390a3a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1315_run0 : Option (Grid 12) := box27686_18_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1315_run0_eq : (box27686_18_gram1314_left.bind (run row27686Orientation.signs 32 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a94091406175957475a390a38573a273827381732173507382a1537197314031762132a0a9402130321087a375a390a3a2732173a0739143a072a371537143717031)) = box27686_18_gram1315_run0 := by decide +kernel

private def box27686_18_gram1315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1315_run0.bind (run row27686Orientation.signs 32 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a940))).map Grid.toRows)
private def box27686_18_gram1315_run32 : Option (Grid 12) := box27686_18_gram1315_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1315_run32_eq : (box27686_18_gram1315_run0.bind (run row27686Orientation.signs 32 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a940)) = box27686_18_gram1315_run32 := by decide +kernel

private def box27686_18_gram1315_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1315_run32.bind (run row27686Orientation.signs 19 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a051))).map Grid.toRows)
private def box27686_18_gram1315_run64 : Option (Grid 12) := box27686_18_gram1315_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1315_run64_eq : (box27686_18_gram1315_run32.bind (run row27686Orientation.signs 19 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a051)) = box27686_18_gram1315_run64 := by decide +kernel

private theorem box27686_18_gram1315_run : box27686_18_gram1314_left.bind (run row27686Orientation.signs 83 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a94091406175957475a390a38573a273827381732173507382a1537197314031762132a0a9402130321087a375a390a3a2732173a0739143a072a371537143717031) = box27686_18_gram1315_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a94091406175957475a390a38573a273827381732173507382a1537197314031762132a0a9402130321087a375a390a3a2732173a0739143a072a371537143717031 box27686_18_gram1315_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a940 box27686_18_gram1315_run32_eq (box27686_18_gram1315_run64_eq))

def box27686_18_gram1315 : Tree 12 := .close 83 0xa165a6736173a382763263718261762132a086b963b9b39898b661a5217398a296718261a0519731a6218621762192a032a0a940914086b998b661a592a390a3a27382738173217350739853954387a182a1967154715371a0519731a6218621762132a0a94091406175957475a390a38573a273827381732173507382a1537197314031762132a0a9402130321087a375a390a3a2732173a0739143a072a371537143717031
private theorem box27686_18_gram1315_checked : box27686_18_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1314_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1315_run (by decide +kernel)

private def box27686_18_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1314_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731a62186217621617587a392a390a3a273827381732173a0735073a37287a182a170514031762132a0a940a27381732173a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1316_run0 : Option (Grid 12) := box27686_18_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1316_run0_eq : (box27686_18_gram1314_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731a62186217621617587a392a390a3a273827381732173a0735073a37287a182a170514031762132a0a940a27381732173a07350739143a072a371537143717031)) = box27686_18_gram1316_run0 := by decide +kernel

private def box27686_18_gram1316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1316_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731))).map Grid.toRows)
private def box27686_18_gram1316_run32 : Option (Grid 12) := box27686_18_gram1316_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1316_run32_eq : (box27686_18_gram1316_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731)) = box27686_18_gram1316_run32 := by decide +kernel

private def box27686_18_gram1316_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1316_run32.bind (run row27686Orientation.signs 13 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b6))).map Grid.toRows)
private def box27686_18_gram1316_run64 : Option (Grid 12) := box27686_18_gram1316_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1316_run64_eq : (box27686_18_gram1316_run32.bind (run row27686Orientation.signs 13 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b6)) = box27686_18_gram1316_run64 := by decide +kernel

private theorem box27686_18_gram1316_run : box27686_18_gram1314_right.bind (run row27686Orientation.signs 77 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731a62186217621617587a392a390a3a273827381732173a0735073a37287a182a170514031762132a0a940a27381732173a07350739143a072a371537143717031) = box27686_18_gram1316_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731a62186217621617587a392a390a3a273827381732173a0735073a37287a182a170514031762132a0a940a27381732173a07350739143a072a371537143717031 box27686_18_gram1316_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731 box27686_18_gram1316_run32_eq (box27686_18_gram1316_run64_eq))

def box27686_18_gram1316 : Tree 12 := .close 77 0x81b6b1766175b1937632b781862132a0914086b963b9b39898b690a3b193a273827381732173a07398a2a372b16287a19671637197318621762192a032a0a9409140b39898b6b29661a5b79482738173a07387a1967170519731a62186217621617587a392a390a3a273827381732173a0735073a37287a182a170514031762132a0a940a27381732173a07350739143a072a371537143717031
private theorem box27686_18_gram1316_checked : box27686_18_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1314_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1316_run (by decide +kernel)

def box27686_18_gram1314 : Tree 12 := .split 4 0x213087a175a1a471 3 7 (46527932630512) box27686_18_gram1315 box27686_18_gram1316
private theorem box27686_18_gram1314_checked : box27686_18_gram1314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1313_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1314_run box27686_18_gram1314_left_eq box27686_18_gram1314_right_eq box27686_18_gram1315_checked box27686_18_gram1316_checked

private def box27686_18_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1313_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a398a296a282a16471a6218621602192a0a94086b921a798b6617575a390a3a27382738173217387a1967153719731a0318621762132a0a940984091402130321084a781a721a7617587a375a390a380a3a27387a182a180a1a471a371a031))).map Grid.toRows)
private def box27686_18_gram1317_run0 : Option (Grid 12) := box27686_18_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1317_run0_eq : (box27686_18_gram1313_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a398a296a282a16471a6218621602192a0a94086b921a798b6617575a390a3a27382738173217387a1967153719731a0318621762132a0a940984091402130321084a781a721a7617587a375a390a380a3a27387a182a180a1a471a371a031)) = box27686_18_gram1317_run0 := by decide +kernel

private def box27686_18_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1317_run0.bind (run row27686Orientation.signs 24 0x6431649063b960a996b8b39898b661a590a398a296a282a16471a6218621602192a0a94086b921a798b6617575a390a3))).map Grid.toRows)
private def box27686_18_gram1317_run32 : Option (Grid 12) := box27686_18_gram1317_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1317_run32_eq : (box27686_18_gram1317_run0.bind (run row27686Orientation.signs 24 0x6431649063b960a996b8b39898b661a590a398a296a282a16471a6218621602192a0a94086b921a798b6617575a390a3)) = box27686_18_gram1317_run32 := by decide +kernel

private theorem box27686_18_gram1317_run : box27686_18_gram1313_right.bind (run row27686Orientation.signs 56 0x6431649063b960a996b8b39898b661a590a398a296a282a16471a6218621602192a0a94086b921a798b6617575a390a3a27382738173217387a1967153719731a0318621762132a0a940984091402130321084a781a721a7617587a375a390a380a3a27387a182a180a1a471a371a031) = box27686_18_gram1317_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x6431649063b960a996b8b39898b661a590a398a296a282a16471a6218621602192a0a94086b921a798b6617575a390a3a27382738173217387a1967153719731a0318621762132a0a940984091402130321084a781a721a7617587a375a390a380a3a27387a182a180a1a471a371a031 box27686_18_gram1317_run0_eq (box27686_18_gram1317_run32_eq)

def box27686_18_gram1317 : Tree 12 := .close 56 0x6431649063b960a996b8b39898b661a590a398a296a282a16471a6218621602192a0a94086b921a798b6617575a390a3a27382738173217387a1967153719731a0318621762132a0a940984091402130321084a781a721a7617587a375a390a380a3a27387a182a180a1a471a371a031
private theorem box27686_18_gram1317_checked : box27686_18_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1313_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1317_run (by decide +kernel)

def box27686_18_gram1313 : Tree 12 := .split 19 0x762132a0a9402130a273827321735371403132a087a375a3a273a0739143a072a37143717031 1 10 (149420420568664) box27686_18_gram1314 box27686_18_gram1317
private theorem box27686_18_gram1313_checked : box27686_18_gram1313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1312_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1313_run box27686_18_gram1313_left_eq box27686_18_gram1313_right_eq box27686_18_gram1314_checked box27686_18_gram1317_checked

private def box27686_18_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1312_right.bind (run row27686Orientation.signs 32 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143a072b16254a1647153719731a031403176216021a9402130321084a743a76175a17487a375a3a2732173a0739143a07287a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_18_gram1318_run0 : Option (Grid 12) := box27686_18_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1318_run0_eq : (box27686_18_gram1312_right.bind (run row27686Orientation.signs 32 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143a072b16254a1647153719731a031403176216021a9402130321084a743a76175a17487a375a3a2732173a0739143a07287a1a4715471a3715371437170317621)) = box27686_18_gram1318_run0 := by decide +kernel

private def box27686_18_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1318_run0.bind (run row27686Orientation.signs 32 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143))).map Grid.toRows)
private def box27686_18_gram1318_run32 : Option (Grid 12) := box27686_18_gram1318_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1318_run32_eq : (box27686_18_gram1318_run0.bind (run row27686Orientation.signs 32 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143)) = box27686_18_gram1318_run32 := by decide +kernel

private def box27686_18_gram1318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1318_run32.bind (run row27686Orientation.signs 9 0xb765b5937632b781b571b371637153713210))).map Grid.toRows)
private def box27686_18_gram1318_run64 : Option (Grid 12) := box27686_18_gram1318_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1318_run64_eq : (box27686_18_gram1318_run32.bind (run row27686Orientation.signs 9 0xb765b5937632b781b571b371637153713210)) = box27686_18_gram1318_run64 := by decide +kernel

private theorem box27686_18_gram1318_run : box27686_18_gram1312_right.bind (run row27686Orientation.signs 73 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143a072b16254a1647153719731a031403176216021a9402130321084a743a76175a17487a375a3a2732173a0739143a07287a1a4715471a3715371437170317621) = box27686_18_gram1318_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143a072b16254a1647153719731a031403176216021a9402130321084a743a76175a17487a375a3a2732173a0739143a07287a1a4715471a3715371437170317621 box27686_18_gram1318_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143 box27686_18_gram1318_run32_eq (box27686_18_gram1318_run64_eq))

def box27686_18_gram1318 : Tree 12 := .close 73 0xb765b5937632b781b571b37163715371321063b9b39898b69576b1766175b79495a3b193985397539543b7818671534197317621a940964091402130321064756175b384957475a390a3b193857321739143a072b16254a1647153719731a031403176216021a9402130321084a743a76175a17487a375a3a2732173a0739143a07287a1a4715471a3715371437170317621
private theorem box27686_18_gram1318_checked : box27686_18_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1312_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1318_run (by decide +kernel)

def box27686_18_gram1312 : Tree 12 := .split 17 0x6451617575a37621321061a5a6537653635240312130321043a752732173a3715371 1 7 (-34816164198943) box27686_18_gram1313 box27686_18_gram1318
private theorem box27686_18_gram1312_checked : box27686_18_gram1312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1311_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1312_run box27686_18_gram1312_left_eq box27686_18_gram1312_right_eq box27686_18_gram1313_checked box27686_18_gram1318_checked

private def box27686_18_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1311_right.bind (run row27686Orientation.signs 16 0x32a061a5a653765363525273a0312130321043a775a3a2732173a072a3717031))).map Grid.toRows)
private def box27686_18_gram1319_run0 : Option (Grid 12) := box27686_18_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1319_run0_eq : (box27686_18_gram1311_right.bind (run row27686Orientation.signs 16 0x32a061a5a653765363525273a0312130321043a775a3a2732173a072a3717031)) = box27686_18_gram1319_run0 := by decide +kernel

private theorem box27686_18_gram1319_run : box27686_18_gram1311_right.bind (run row27686Orientation.signs 16 0x32a061a5a653765363525273a0312130321043a775a3a2732173a072a3717031) = box27686_18_gram1319_run0 :=
  box27686_18_gram1319_run0_eq

private def box27686_18_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1319_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1319_left : Option (Grid 12) := box27686_18_gram1319_leftRows.map Grid.ofRows
private theorem box27686_18_gram1319_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1319_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1319_left := by decide +kernel

private def box27686_18_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1319_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1319_right : Option (Grid 12) := box27686_18_gram1319_rightRows.map Grid.ofRows
private theorem box27686_18_gram1319_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1319_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1319_right := by decide +kernel

private def box27686_18_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1319_left.bind (run row27686Orientation.signs 22 0x82732173762132a0a940617587a3a2732173a372762132a0a2732173403132a0a273a073a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1320_run0 : Option (Grid 12) := box27686_18_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1320_run0_eq : (box27686_18_gram1319_left.bind (run row27686Orientation.signs 22 0x82732173762132a0a940617587a3a2732173a372762132a0a2732173403132a0a273a073a072a37143717031)) = box27686_18_gram1320_run0 := by decide +kernel

private theorem box27686_18_gram1320_run : box27686_18_gram1319_left.bind (run row27686Orientation.signs 22 0x82732173762132a0a940617587a3a2732173a372762132a0a2732173403132a0a273a073a072a37143717031) = box27686_18_gram1320_run0 :=
  box27686_18_gram1320_run0_eq

private def box27686_18_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1320_run0 0 0 1 10 (149420420568664) false).map Grid.toRows)
private def box27686_18_gram1320_left : Option (Grid 12) := box27686_18_gram1320_leftRows.map Grid.ofRows
private theorem box27686_18_gram1320_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1320_run0 0 0 1 10 (149420420568664) false = box27686_18_gram1320_left := by decide +kernel

private def box27686_18_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1320_run0 0 0 1 10 (149420420568664) true).map Grid.toRows)
private def box27686_18_gram1320_right : Option (Grid 12) := box27686_18_gram1320_rightRows.map Grid.ofRows
private theorem box27686_18_gram1320_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1320_run0 0 0 1 10 (149420420568664) true = box27686_18_gram1320_right := by decide +kernel

private def box27686_18_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1320_left.bind (run row27686Orientation.signs 25 0x32a0a940617590a3a273a372a0517051762132a0a94021a7a27321735073a051705132a0a073507353717051507387a175a1))).map Grid.toRows)
private def box27686_18_gram1321_run0 : Option (Grid 12) := box27686_18_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1321_run0_eq : (box27686_18_gram1320_left.bind (run row27686Orientation.signs 25 0x32a0a940617590a3a273a372a0517051762132a0a94021a7a27321735073a051705132a0a073507353717051507387a175a1)) = box27686_18_gram1321_run0 := by decide +kernel

private theorem box27686_18_gram1321_run : box27686_18_gram1320_left.bind (run row27686Orientation.signs 25 0x32a0a940617590a3a273a372a0517051762132a0a94021a7a27321735073a051705132a0a073507353717051507387a175a1) = box27686_18_gram1321_run0 :=
  box27686_18_gram1321_run0_eq

private def box27686_18_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1321_run0 0 0 3 7 (58436791269316) false).map Grid.toRows)
private def box27686_18_gram1321_left : Option (Grid 12) := box27686_18_gram1321_leftRows.map Grid.ofRows
private theorem box27686_18_gram1321_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1321_run0 0 0 3 7 (58436791269316) false = box27686_18_gram1321_left := by decide +kernel

private def box27686_18_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1321_run0 0 0 3 7 (58436791269316) true).map Grid.toRows)
private def box27686_18_gram1321_right : Option (Grid 12) := box27686_18_gram1321_rightRows.map Grid.ofRows
private theorem box27686_18_gram1321_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1321_run0 0 0 3 7 (58436791269316) true = box27686_18_gram1321_right := by decide +kernel

private def box27686_18_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1321_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371973176219840914084a7617587a390a380a32173a3724031762132a0a940a2732173a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1322_run0 : Option (Grid 12) := box27686_18_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1322_run0_eq : (box27686_18_gram1321_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371973176219840914084a7617587a390a380a32173a3724031762132a0a940a2732173a07380739143a072a37143717031)) = box27686_18_gram1322_run0 := by decide +kernel

private theorem box27686_18_gram1322_run : box27686_18_gram1321_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371973176219840914084a7617587a390a380a32173a3724031762132a0a940a2732173a07380739143a072a37143717031) = box27686_18_gram1322_run0 :=
  box27686_18_gram1322_run0_eq

def box27686_18_gram1322 : Tree 12 := .close 31 0x63b996b8b39898b6967186716371973176219840914084a7617587a390a380a32173a3724031762132a0a940a2732173a07380739143a072a37143717031
private theorem box27686_18_gram1322_checked : box27686_18_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1321_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1322_run (by decide +kernel)

private def box27686_18_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1321_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1323_run0 : Option (Grid 12) := box27686_18_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1323_run0_eq : (box27686_18_gram1321_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a37143717031)) = box27686_18_gram1323_run0 := by decide +kernel

private theorem box27686_18_gram1323_run : box27686_18_gram1321_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a37143717031) = box27686_18_gram1323_run0 :=
  box27686_18_gram1323_run0_eq

def box27686_18_gram1323 : Tree 12 := .close 25 0x63b996b8b39898b663759671867197317621984084a721a787a390a380a3a2732173a07380739143a372a072a37143717031
private theorem box27686_18_gram1323_checked : box27686_18_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1321_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1323_run (by decide +kernel)

def box27686_18_gram1321 : Tree 12 := .split 25 0x32a0a940617590a3a273a372a0517051762132a0a94021a7a27321735073a051705132a0a073507353717051507387a175a1 3 7 (58436791269316) box27686_18_gram1322 box27686_18_gram1323
private theorem box27686_18_gram1321_checked : box27686_18_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1320_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1321_run box27686_18_gram1321_left_eq box27686_18_gram1321_right_eq box27686_18_gram1322_checked box27686_18_gram1323_checked

private def box27686_18_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1320_right.bind (run row27686Orientation.signs 32 0x218681a561a585a382a321a38573a273a372a6218621a3212130321086b932a781a721a798b6617587a396a375a382a3a2738273a37282a163715371a62186217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031))).map Grid.toRows)
private def box27686_18_gram1324_run0 : Option (Grid 12) := box27686_18_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1324_run0_eq : (box27686_18_gram1320_right.bind (run row27686Orientation.signs 32 0x218681a561a585a382a321a38573a273a372a6218621a3212130321086b932a781a721a798b6617587a396a375a382a3a2738273a37282a163715371a62186217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031)) = box27686_18_gram1324_run0 := by decide +kernel

private def box27686_18_gram1324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1324_run0.bind (run row27686Orientation.signs 22 0x218681a561a585a382a321a38573a273a372a6218621a3212130321086b932a781a721a798b6617587a396a3))).map Grid.toRows)
private def box27686_18_gram1324_run32 : Option (Grid 12) := box27686_18_gram1324_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1324_run32_eq : (box27686_18_gram1324_run0.bind (run row27686Orientation.signs 22 0x218681a561a585a382a321a38573a273a372a6218621a3212130321086b932a781a721a798b6617587a396a3)) = box27686_18_gram1324_run32 := by decide +kernel

private theorem box27686_18_gram1324_run : box27686_18_gram1320_right.bind (run row27686Orientation.signs 54 0x218681a561a585a382a321a38573a273a372a6218621a3212130321086b932a781a721a798b6617587a396a375a382a3a2738273a37282a163715371a62186217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031) = box27686_18_gram1324_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x218681a561a585a382a321a38573a273a372a6218621a3212130321086b932a781a721a798b6617587a396a375a382a3a2738273a37282a163715371a62186217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031 box27686_18_gram1324_run0_eq (box27686_18_gram1324_run32_eq)

def box27686_18_gram1324 : Tree 12 := .close 54 0x218681a561a585a382a321a38573a273a372a6218621a3212130321086b932a781a721a798b6617587a396a375a382a3a2738273a37282a163715371a62186217621a321632132a0a94098402130321084a782a732a721a7617587a390a380a3a27387a175a180a1a371a031
private theorem box27686_18_gram1324_checked : box27686_18_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1320_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1324_run (by decide +kernel)

def box27686_18_gram1320 : Tree 12 := .split 22 0x82732173762132a0a940617587a3a2732173a372762132a0a2732173403132a0a273a073a072a37143717031 1 10 (149420420568664) box27686_18_gram1321 box27686_18_gram1324
private theorem box27686_18_gram1320_checked : box27686_18_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1319_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1320_run box27686_18_gram1320_left_eq box27686_18_gram1320_right_eq box27686_18_gram1321_checked box27686_18_gram1324_checked

private def box27686_18_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1319_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617575a382a3a27382738173a372967186719731762198402130321084a781a721a7617587a375a380a3a273a073975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a471a3715371437170317621))).map Grid.toRows)
private def box27686_18_gram1325_run0 : Option (Grid 12) := box27686_18_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1325_run0_eq : (box27686_18_gram1319_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617575a382a3a27382738173a372967186719731762198402130321084a781a721a7617587a375a380a3a273a073975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a471a3715371437170317621)) = box27686_18_gram1325_run0 := by decide +kernel

private def box27686_18_gram1325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1325_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b6617575a382a3a27382738173a372967186719731762198402130321084a781a721a7617587a375a3))).map Grid.toRows)
private def box27686_18_gram1325_run32 : Option (Grid 12) := box27686_18_gram1325_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1325_run32_eq : (box27686_18_gram1325_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b6617575a382a3a27382738173a372967186719731762198402130321084a781a721a7617587a375a3)) = box27686_18_gram1325_run32 := by decide +kernel

private theorem box27686_18_gram1325_run : box27686_18_gram1319_right.bind (run row27686Orientation.signs 56 0x826186b996b898b6617575a382a3a27382738173a372967186719731762198402130321084a781a721a7617587a375a380a3a273a073975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a471a3715371437170317621) = box27686_18_gram1325_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x826186b996b898b6617575a382a3a27382738173a372967186719731762198402130321084a781a721a7617587a375a380a3a273a073975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a471a3715371437170317621 box27686_18_gram1325_run0_eq (box27686_18_gram1325_run32_eq)

def box27686_18_gram1325 : Tree 12 := .close 56 0x826186b996b898b6617575a382a3a27382738173a372967186719731762198402130321084a781a721a7617587a375a380a3a273a073975395439143a37287a154a180a15371954153414031762132a02130321043a721a76175a17475a3a273a073a072a471a3715371437170317621
private theorem box27686_18_gram1325_checked : box27686_18_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1319_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1325_run (by decide +kernel)

def box27686_18_gram1319 : Tree 12 := .split 16 0x32a061a5a653765363525273a0312130321043a775a3a2732173a072a3717031 1 7 (-34816164198943) box27686_18_gram1320 box27686_18_gram1325
private theorem box27686_18_gram1319_checked : box27686_18_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1311_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1319_run box27686_18_gram1319_left_eq box27686_18_gram1319_right_eq box27686_18_gram1320_checked box27686_18_gram1325_checked

def box27686_18_gram1311 : Tree 12 := .split 9 0x53713210a974637275a154a1a47121303210 3 7 (52482361949914) box27686_18_gram1312 box27686_18_gram1319
theorem box27686_18_gram1311_checked : box27686_18_gram1311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1287_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1311_run box27686_18_gram1311_left_eq box27686_18_gram1311_right_eq box27686_18_gram1312_checked box27686_18_gram1319_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
