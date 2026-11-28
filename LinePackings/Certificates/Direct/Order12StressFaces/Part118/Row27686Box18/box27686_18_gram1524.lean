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
private def box27686_18_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1488_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_18_gram1524_run0 : Option (Grid 12) := box27686_18_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1524_run0_eq : (box27686_18_gram1488_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_18_gram1524_run0 := by decide +kernel

private theorem box27686_18_gram1524_run : box27686_18_gram1488_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_18_gram1524_run0 :=
  box27686_18_gram1524_run0_eq

private def box27686_18_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1524_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram1524_left : Option (Grid 12) := box27686_18_gram1524_leftRows.map Grid.ofRows
private theorem box27686_18_gram1524_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1524_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1524_left := by decide +kernel

private def box27686_18_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1524_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram1524_right : Option (Grid 12) := box27686_18_gram1524_rightRows.map Grid.ofRows
private theorem box27686_18_gram1524_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1524_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1524_right := by decide +kernel

private def box27686_18_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1524_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_18_gram1525_run0 : Option (Grid 12) := box27686_18_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1525_run0_eq : (box27686_18_gram1524_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_18_gram1525_run0 := by decide +kernel

private theorem box27686_18_gram1525_run : box27686_18_gram1524_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_18_gram1525_run0 :=
  box27686_18_gram1525_run0_eq

private def box27686_18_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1525_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram1525_left : Option (Grid 12) := box27686_18_gram1525_leftRows.map Grid.ofRows
private theorem box27686_18_gram1525_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1525_run0 0 0 3 7 (100117796505132) false = box27686_18_gram1525_left := by decide +kernel

private def box27686_18_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1525_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram1525_right : Option (Grid 12) := box27686_18_gram1525_rightRows.map Grid.ofRows
private theorem box27686_18_gram1525_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1525_run0 0 0 3 7 (100117796505132) true = box27686_18_gram1525_right := by decide +kernel

private def box27686_18_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1525_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_18_gram1526_run0 : Option (Grid 12) := box27686_18_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1526_run0_eq : (box27686_18_gram1525_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_18_gram1526_run0 := by decide +kernel

private theorem box27686_18_gram1526_run : box27686_18_gram1525_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_18_gram1526_run0 :=
  box27686_18_gram1526_run0_eq

private def box27686_18_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1526_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1526_left : Option (Grid 12) := box27686_18_gram1526_leftRows.map Grid.ofRows
private theorem box27686_18_gram1526_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1526_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1526_left := by decide +kernel

private def box27686_18_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1526_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1526_right : Option (Grid 12) := box27686_18_gram1526_rightRows.map Grid.ofRows
private theorem box27686_18_gram1526_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1526_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1526_right := by decide +kernel

private def box27686_18_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1526_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031))).map Grid.toRows)
private def box27686_18_gram1527_run0 : Option (Grid 12) := box27686_18_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1527_run0_eq : (box27686_18_gram1526_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031)) = box27686_18_gram1527_run0 := by decide +kernel

private theorem box27686_18_gram1527_run : box27686_18_gram1526_left.bind (run row27686Orientation.signs 6 0x403132709143a07243717031) = box27686_18_gram1527_run0 :=
  box27686_18_gram1527_run0_eq

private def box27686_18_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1527_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1527_left : Option (Grid 12) := box27686_18_gram1527_leftRows.map Grid.ofRows
private theorem box27686_18_gram1527_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1527_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1527_left := by decide +kernel

private def box27686_18_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1527_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1527_right : Option (Grid 12) := box27686_18_gram1527_rightRows.map Grid.ofRows
private theorem box27686_18_gram1527_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1527_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1527_right := by decide +kernel

private def box27686_18_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1527_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_18_gram1528_run0 : Option (Grid 12) := box27686_18_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1528_run0_eq : (box27686_18_gram1527_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_18_gram1528_run0 := by decide +kernel

private theorem box27686_18_gram1528_run : box27686_18_gram1527_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_18_gram1528_run0 :=
  box27686_18_gram1528_run0_eq

private def box27686_18_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1528_run0 0 0 3 7 (94163367185730) false).map Grid.toRows)
private def box27686_18_gram1528_left : Option (Grid 12) := box27686_18_gram1528_leftRows.map Grid.ofRows
private theorem box27686_18_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1528_run0 0 0 3 7 (94163367185730) false = box27686_18_gram1528_left := by decide +kernel

private def box27686_18_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1528_run0 0 0 3 7 (94163367185730) true).map Grid.toRows)
private def box27686_18_gram1528_right : Option (Grid 12) := box27686_18_gram1528_rightRows.map Grid.ofRows
private theorem box27686_18_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1528_run0 0 0 3 7 (94163367185730) true = box27686_18_gram1528_right := by decide +kernel

private def box27686_18_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1528_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759671957186217621984061a5857382739753a6537653635287a1954184a02130632021a78493a273527380738571403198a03270a940974043a732a787a3a07380739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1529_run0 : Option (Grid 12) := box27686_18_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1529_run0_eq : (box27686_18_gram1528_left.bind (run row27686Orientation.signs 32 0x826186b996b89675867561759671957186217621984061a5857382739753a6537653635287a1954184a02130632021a78493a273527380738571403198a03270a940974043a732a787a3a07380739143a0726072a371537143717031)) = box27686_18_gram1529_run0 := by decide +kernel

private def box27686_18_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1529_run0.bind (run row27686Orientation.signs 14 0x826186b996b89675867561759671957186217621984061a585738273))).map Grid.toRows)
private def box27686_18_gram1529_run32 : Option (Grid 12) := box27686_18_gram1529_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1529_run32_eq : (box27686_18_gram1529_run0.bind (run row27686Orientation.signs 14 0x826186b996b89675867561759671957186217621984061a585738273)) = box27686_18_gram1529_run32 := by decide +kernel

private theorem box27686_18_gram1529_run : box27686_18_gram1528_left.bind (run row27686Orientation.signs 46 0x826186b996b89675867561759671957186217621984061a5857382739753a6537653635287a1954184a02130632021a78493a273527380738571403198a03270a940974043a732a787a3a07380739143a0726072a371537143717031) = box27686_18_gram1529_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x826186b996b89675867561759671957186217621984061a5857382739753a6537653635287a1954184a02130632021a78493a273527380738571403198a03270a940974043a732a787a3a07380739143a0726072a371537143717031 box27686_18_gram1529_run0_eq (box27686_18_gram1529_run32_eq)

def box27686_18_gram1529 : Tree 12 := .close 46 0x826186b996b89675867561759671957186217621984061a5857382739753a6537653635287a1954184a02130632021a78493a273527380738571403198a03270a940974043a732a787a3a07380739143a0726072a371537143717031
private theorem box27686_18_gram1529_checked : box27686_18_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1528_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1529_run (by decide +kernel)

private def box27686_18_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1528_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675867561759783957186217621984061a5975376539541a62184a021306320612021a78573a2738273807391433270213043a732a787a38493a073a0726072a371537170313270))).map Grid.toRows)
private def box27686_18_gram1530_run0 : Option (Grid 12) := box27686_18_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1530_run0_eq : (box27686_18_gram1528_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675867561759783957186217621984061a5975376539541a62184a021306320612021a78573a2738273807391433270213043a732a787a38493a073a0726072a371537170313270)) = box27686_18_gram1530_run0 := by decide +kernel

private def box27686_18_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1530_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b69675867561759783))).map Grid.toRows)
private def box27686_18_gram1530_run32 : Option (Grid 12) := box27686_18_gram1530_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1530_run32_eq : (box27686_18_gram1530_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b69675867561759783)) = box27686_18_gram1530_run32 := by decide +kernel

private theorem box27686_18_gram1530_run : box27686_18_gram1528_right.bind (run row27686Orientation.signs 40 0x862186b996b898b69675867561759783957186217621984061a5975376539541a62184a021306320612021a78573a2738273807391433270213043a732a787a38493a073a0726072a371537170313270) = box27686_18_gram1530_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862186b996b898b69675867561759783957186217621984061a5975376539541a62184a021306320612021a78573a2738273807391433270213043a732a787a38493a073a0726072a371537170313270 box27686_18_gram1530_run0_eq (box27686_18_gram1530_run32_eq)

def box27686_18_gram1530 : Tree 12 := .close 40 0x862186b996b898b69675867561759783957186217621984061a5975376539541a62184a021306320612021a78573a2738273807391433270213043a732a787a38493a073a0726072a371537170313270
private theorem box27686_18_gram1530_checked : box27686_18_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1528_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1530_run (by decide +kernel)

def box27686_18_gram1528 : Tree 12 := .split 3 0x75a154a1a471 3 7 (94163367185730) box27686_18_gram1529 box27686_18_gram1530
private theorem box27686_18_gram1528_checked : box27686_18_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1527_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1528_run box27686_18_gram1528_left_eq box27686_18_gram1528_right_eq box27686_18_gram1529_checked box27686_18_gram1530_checked

private def box27686_18_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1527_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a9838573a372a27186217621a32198a0a94097402130321021a761a587a380a382739753a3729571a271a05195415031a62121306320321021a75073615254715371a2715271213032a721a7a27375a1a471a371))).map Grid.toRows)
private def box27686_18_gram1531_run0 : Option (Grid 12) := box27686_18_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1531_run0_eq : (box27686_18_gram1527_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a9838573a372a27186217621a32198a0a94097402130321021a761a587a380a382739753a3729571a271a05195415031a62121306320321021a75073615254715371a2715271213032a721a7a27375a1a471a371)) = box27686_18_gram1531_run0 := by decide +kernel

private def box27686_18_gram1531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1531_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b696758675637598a387a385a3a9838573a372a27186217621a32198a0a9409740))).map Grid.toRows)
private def box27686_18_gram1531_run32 : Option (Grid 12) := box27686_18_gram1531_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1531_run32_eq : (box27686_18_gram1531_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b696758675637598a387a385a3a9838573a372a27186217621a32198a0a9409740)) = box27686_18_gram1531_run32 := by decide +kernel

private theorem box27686_18_gram1531_run : box27686_18_gram1527_right.bind (run row27686Orientation.signs 51 0x63b8b39898b696758675637598a387a385a3a9838573a372a27186217621a32198a0a94097402130321021a761a587a380a382739753a3729571a271a05195415031a62121306320321021a75073615254715371a2715271213032a721a7a27375a1a471a371) = box27686_18_gram1531_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b8b39898b696758675637598a387a385a3a9838573a372a27186217621a32198a0a94097402130321021a761a587a380a382739753a3729571a271a05195415031a62121306320321021a75073615254715371a2715271213032a721a7a27375a1a471a371 box27686_18_gram1531_run0_eq (box27686_18_gram1531_run32_eq)

def box27686_18_gram1531 : Tree 12 := .close 51 0x63b8b39898b696758675637598a387a385a3a9838573a372a27186217621a32198a0a94097402130321021a761a587a380a382739753a3729571a271a05195415031a62121306320321021a75073615254715371a2715271213032a721a7a27375a1a471a371
private theorem box27686_18_gram1531_checked : box27686_18_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1527_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1531_run (by decide +kernel)

def box27686_18_gram1527 : Tree 12 := .split 6 0x403132709143a07243717031 1 10 (126806222895172) box27686_18_gram1528 box27686_18_gram1531
private theorem box27686_18_gram1527_checked : box27686_18_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1526_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1527_run box27686_18_gram1527_left_eq box27686_18_gram1527_right_eq box27686_18_gram1528_checked box27686_18_gram1531_checked

private def box27686_18_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1526_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27352732130321021a7a27397537653a372a271954132a097402130632021a7a27353714031327043a732a7a974a0739143a072607275a15471a371437197417031))).map Grid.toRows)
private def box27686_18_gram1532_run0 : Option (Grid 12) := box27686_18_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1532_run0_eq : (box27686_18_gram1526_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27352732130321021a7a27397537653a372a271954132a097402130632021a7a27353714031327043a732a7a974a0739143a072607275a15471a371437197417031)) = box27686_18_gram1532_run0 := by decide +kernel

private def box27686_18_gram1532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1532_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a273))).map Grid.toRows)
private def box27686_18_gram1532_run32 : Option (Grid 12) := box27686_18_gram1532_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1532_run32_eq : (box27686_18_gram1532_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a273)) = box27686_18_gram1532_run32 := by decide +kernel

private def box27686_18_gram1532_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1532_run32.bind (run row27686Orientation.signs 28 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a5))).map Grid.toRows)
private def box27686_18_gram1532_run64 : Option (Grid 12) := box27686_18_gram1532_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1532_run64_eq : (box27686_18_gram1532_run32.bind (run row27686Orientation.signs 28 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a5)) = box27686_18_gram1532_run64 := by decide +kernel

private theorem box27686_18_gram1532_run : box27686_18_gram1526_right.bind (run row27686Orientation.signs 92 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27352732130321021a7a27397537653a372a271954132a097402130632021a7a27353714031327043a732a7a974a0739143a072607275a15471a371437197417031) = box27686_18_gram1532_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27352732130321021a7a27397537653a372a271954132a097402130632021a7a27353714031327043a732a7a974a0739143a072607275a15471a371437197417031 box27686_18_gram1532_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a273 box27686_18_gram1532_run32_eq (box27686_18_gram1532_run64_eq))

def box27686_18_gram1532 : Tree 12 := .close 92 0x826186b996b898b69675617582a38671762198a0a9402130321021a7617587a3a27382738173a0738073a37287a176212130321021a761a587a3a2737653a37263525271a621213063206120321021a7a273a37260722130321021a7a2737653a37221306320321021a7a273a37260722130321021a7a27352732130321021a7a27397537653a372a271954132a097402130632021a7a27353714031327043a732a7a974a0739143a072607275a15471a371437197417031
private theorem box27686_18_gram1532_checked : box27686_18_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1526_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1532_run (by decide +kernel)

def box27686_18_gram1526 : Tree 12 := .split 2 0x43a7a371 1 7 (-34816164198943) box27686_18_gram1527 box27686_18_gram1532
private theorem box27686_18_gram1526_checked : box27686_18_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1525_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1526_run box27686_18_gram1526_left_eq box27686_18_gram1526_right_eq box27686_18_gram1527_checked box27686_18_gram1532_checked

private def box27686_18_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1525_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_18_gram1533_run0 : Option (Grid 12) := box27686_18_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1533_run0_eq : (box27686_18_gram1525_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_18_gram1533_run0 := by decide +kernel

private theorem box27686_18_gram1533_run : box27686_18_gram1525_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_18_gram1533_run0 :=
  box27686_18_gram1533_run0_eq

private def box27686_18_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1533_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1533_left : Option (Grid 12) := box27686_18_gram1533_leftRows.map Grid.ofRows
private theorem box27686_18_gram1533_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1533_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1533_left := by decide +kernel

private def box27686_18_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1533_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1533_right : Option (Grid 12) := box27686_18_gram1533_rightRows.map Grid.ofRows
private theorem box27686_18_gram1533_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1533_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1533_right := by decide +kernel

private def box27686_18_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1533_left.bind (run row27686Orientation.signs 14 0x21a7a27121a7a271213043714031327043a732a7a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1534_run0 : Option (Grid 12) := box27686_18_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1534_run0_eq : (box27686_18_gram1533_left.bind (run row27686Orientation.signs 14 0x21a7a27121a7a271213043714031327043a732a7a072a37143717031)) = box27686_18_gram1534_run0 := by decide +kernel

private theorem box27686_18_gram1534_run : box27686_18_gram1533_left.bind (run row27686Orientation.signs 14 0x21a7a27121a7a271213043714031327043a732a7a072a37143717031) = box27686_18_gram1534_run0 :=
  box27686_18_gram1534_run0_eq

private def box27686_18_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1534_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1534_left : Option (Grid 12) := box27686_18_gram1534_leftRows.map Grid.ofRows
private theorem box27686_18_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1534_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1534_left := by decide +kernel

private def box27686_18_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1534_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1534_right : Option (Grid 12) := box27686_18_gram1534_rightRows.map Grid.ofRows
private theorem box27686_18_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1534_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1534_right := by decide +kernel

private def box27686_18_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1534_left.bind (run row27686Orientation.signs 32 0xa1828132a27182612130321086b996b821a79675617582a386719571a271762182a098402130321021a761a59753a2719541a62184a097402130321021a784938073914376a2615252a154715371a2715271403198a0a9402130321043a721a787a380a3a07375a1a471a371a271))).map Grid.toRows)
private def box27686_18_gram1535_run0 : Option (Grid 12) := box27686_18_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1535_run0_eq : (box27686_18_gram1534_left.bind (run row27686Orientation.signs 32 0xa1828132a27182612130321086b996b821a79675617582a386719571a271762182a098402130321021a761a59753a2719541a62184a097402130321021a784938073914376a2615252a154715371a2715271403198a0a9402130321043a721a787a380a3a07375a1a471a371a271)) = box27686_18_gram1535_run0 := by decide +kernel

private def box27686_18_gram1535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1535_run0.bind (run row27686Orientation.signs 23 0xa1828132a27182612130321086b996b821a79675617582a386719571a271762182a098402130321021a761a59753))).map Grid.toRows)
private def box27686_18_gram1535_run32 : Option (Grid 12) := box27686_18_gram1535_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1535_run32_eq : (box27686_18_gram1535_run0.bind (run row27686Orientation.signs 23 0xa1828132a27182612130321086b996b821a79675617582a386719571a271762182a098402130321021a761a59753)) = box27686_18_gram1535_run32 := by decide +kernel

private theorem box27686_18_gram1535_run : box27686_18_gram1534_left.bind (run row27686Orientation.signs 55 0xa1828132a27182612130321086b996b821a79675617582a386719571a271762182a098402130321021a761a59753a2719541a62184a097402130321021a784938073914376a2615252a154715371a2715271403198a0a9402130321043a721a787a380a3a07375a1a471a371a271) = box27686_18_gram1535_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa1828132a27182612130321086b996b821a79675617582a386719571a271762182a098402130321021a761a59753a2719541a62184a097402130321021a784938073914376a2615252a154715371a2715271403198a0a9402130321043a721a787a380a3a07375a1a471a371a271 box27686_18_gram1535_run0_eq (box27686_18_gram1535_run32_eq)

def box27686_18_gram1535 : Tree 12 := .close 55 0xa1828132a27182612130321086b996b821a79675617582a386719571a271762182a098402130321021a761a59753a2719541a62184a097402130321021a784938073914376a2615252a154715371a2715271403198a0a9402130321043a721a787a380a3a07375a1a471a371a271
private theorem box27686_18_gram1535_checked : box27686_18_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1534_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1535_run (by decide +kernel)

private def box27686_18_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1534_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a371a271))).map Grid.toRows)
private def box27686_18_gram1536_run0 : Option (Grid 12) := box27686_18_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1536_run0_eq : (box27686_18_gram1534_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a371a271)) = box27686_18_gram1536_run0 := by decide +kernel

private theorem box27686_18_gram1536_run : box27686_18_gram1534_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a371a271) = box27686_18_gram1536_run0 :=
  box27686_18_gram1536_run0_eq

def box27686_18_gram1536 : Tree 12 := .close 9 0x21a7a273a3722130321032a721a7a371a271
private theorem box27686_18_gram1536_checked : box27686_18_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1534_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1536_run (by decide +kernel)

def box27686_18_gram1534 : Tree 12 := .split 14 0x21a7a27121a7a271213043714031327043a732a7a072a37143717031 1 10 (126806222895172) box27686_18_gram1535 box27686_18_gram1536
private theorem box27686_18_gram1534_checked : box27686_18_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1533_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1534_run box27686_18_gram1534_left_eq box27686_18_gram1534_right_eq box27686_18_gram1535_checked box27686_18_gram1536_checked

private def box27686_18_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1533_right.bind (run row27686Orientation.signs 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_18_gram1537_run0 : Option (Grid 12) := box27686_18_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1537_run0_eq : (box27686_18_gram1533_right.bind (run row27686Orientation.signs 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271)) = box27686_18_gram1537_run0 := by decide +kernel

private theorem box27686_18_gram1537_run : box27686_18_gram1533_right.bind (run row27686Orientation.signs 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271) = box27686_18_gram1537_run0 :=
  box27686_18_gram1537_run0_eq

def box27686_18_gram1537 : Tree 12 := .close 12 0x21a7a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_18_gram1537_checked : box27686_18_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1533_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1537_run (by decide +kernel)

def box27686_18_gram1533 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-34816164198943) box27686_18_gram1534 box27686_18_gram1537
private theorem box27686_18_gram1533_checked : box27686_18_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1525_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1533_run box27686_18_gram1533_left_eq box27686_18_gram1533_right_eq box27686_18_gram1534_checked box27686_18_gram1537_checked

def box27686_18_gram1525 : Tree 12 := .split 2 0x54a1a471 3 7 (100117796505132) box27686_18_gram1526 box27686_18_gram1533
private theorem box27686_18_gram1525_checked : box27686_18_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1524_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1525_run box27686_18_gram1525_left_eq box27686_18_gram1525_right_eq box27686_18_gram1526_checked box27686_18_gram1533_checked

private def box27686_18_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1524_right.bind (run row27686Orientation.signs 13 0x2130327070a2a051705150315043534132a7a27375a154a1a371))).map Grid.toRows)
private def box27686_18_gram1538_run0 : Option (Grid 12) := box27686_18_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1538_run0_eq : (box27686_18_gram1524_right.bind (run row27686Orientation.signs 13 0x2130327070a2a051705150315043534132a7a27375a154a1a371)) = box27686_18_gram1538_run0 := by decide +kernel

private theorem box27686_18_gram1538_run : box27686_18_gram1524_right.bind (run row27686Orientation.signs 13 0x2130327070a2a051705150315043534132a7a27375a154a1a371) = box27686_18_gram1538_run0 :=
  box27686_18_gram1538_run0_eq

private def box27686_18_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1538_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram1538_left : Option (Grid 12) := box27686_18_gram1538_leftRows.map Grid.ofRows
private theorem box27686_18_gram1538_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1538_run0 0 0 3 7 (100117796505132) false = box27686_18_gram1538_left := by decide +kernel

private def box27686_18_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1538_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram1538_right : Option (Grid 12) := box27686_18_gram1538_rightRows.map Grid.ofRows
private theorem box27686_18_gram1538_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1538_run0 0 0 3 7 (100117796505132) true = box27686_18_gram1538_right := by decide +kernel

private def box27686_18_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1538_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271))).map Grid.toRows)
private def box27686_18_gram1539_run0 : Option (Grid 12) := box27686_18_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1539_run0_eq : (box27686_18_gram1538_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271)) = box27686_18_gram1539_run0 := by decide +kernel

private theorem box27686_18_gram1539_run : box27686_18_gram1538_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271) = box27686_18_gram1539_run0 :=
  box27686_18_gram1539_run0_eq

def box27686_18_gram1539 : Tree 12 := .close 12 0x312021a7a273a37232712130321032a721a7a273a3713271
private theorem box27686_18_gram1539_checked : box27686_18_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1538_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1539_run (by decide +kernel)

private def box27686_18_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1538_right.bind (run row27686Orientation.signs 9 0x321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_18_gram1540_run0 : Option (Grid 12) := box27686_18_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1540_run0_eq : (box27686_18_gram1538_right.bind (run row27686Orientation.signs 9 0x321021a7a273a372a2713271213032a7a371)) = box27686_18_gram1540_run0 := by decide +kernel

private theorem box27686_18_gram1540_run : box27686_18_gram1538_right.bind (run row27686Orientation.signs 9 0x321021a7a273a372a2713271213032a7a371) = box27686_18_gram1540_run0 :=
  box27686_18_gram1540_run0_eq

def box27686_18_gram1540 : Tree 12 := .close 9 0x321021a7a273a372a2713271213032a7a371
private theorem box27686_18_gram1540_checked : box27686_18_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1538_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1540_run (by decide +kernel)

def box27686_18_gram1538 : Tree 12 := .split 13 0x2130327070a2a051705150315043534132a7a27375a154a1a371 3 7 (100117796505132) box27686_18_gram1539 box27686_18_gram1540
private theorem box27686_18_gram1538_checked : box27686_18_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1524_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1538_run box27686_18_gram1538_left_eq box27686_18_gram1538_right_eq box27686_18_gram1539_checked box27686_18_gram1540_checked

def box27686_18_gram1524 : Tree 12 := .split 1 0x4371 1 10 (138304980232201) box27686_18_gram1525 box27686_18_gram1538
theorem box27686_18_gram1524_checked : box27686_18_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1488_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1524_run box27686_18_gram1524_left_eq box27686_18_gram1524_right_eq box27686_18_gram1525_checked box27686_18_gram1538_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
