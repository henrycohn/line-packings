module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1572_right.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_19_gram1610_run0 : Option (Grid 12) := box27686_19_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1610_run0_eq : (box27686_19_gram1572_right.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_19_gram1610_run0 := by decide +kernel

private theorem box27686_19_gram1610_run : box27686_19_gram1572_right.bind (run row27686Orientation.signs 2 0x43717031) = box27686_19_gram1610_run0 :=
  box27686_19_gram1610_run0_eq

private def box27686_19_gram1610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1610_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram1610_left : Option (Grid 12) := box27686_19_gram1610_leftRows.map Grid.ofRows
private theorem box27686_19_gram1610_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1610_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1610_left := by decide +kernel

private def box27686_19_gram1610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1610_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram1610_right : Option (Grid 12) := box27686_19_gram1610_rightRows.map Grid.ofRows
private theorem box27686_19_gram1610_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1610_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1610_right := by decide +kernel

private def box27686_19_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1610_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_19_gram1611_run0 : Option (Grid 12) := box27686_19_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1611_run0_eq : (box27686_19_gram1610_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_19_gram1611_run0 := by decide +kernel

private theorem box27686_19_gram1611_run : box27686_19_gram1610_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_19_gram1611_run0 :=
  box27686_19_gram1611_run0_eq

private def box27686_19_gram1611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1611_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
private def box27686_19_gram1611_left : Option (Grid 12) := box27686_19_gram1611_leftRows.map Grid.ofRows
private theorem box27686_19_gram1611_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1611_run0 0 0 3 7 (100432137046965) false = box27686_19_gram1611_left := by decide +kernel

private def box27686_19_gram1611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1611_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
private def box27686_19_gram1611_right : Option (Grid 12) := box27686_19_gram1611_rightRows.map Grid.ofRows
private theorem box27686_19_gram1611_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1611_run0 0 0 3 7 (100432137046965) true = box27686_19_gram1611_right := by decide +kernel

private def box27686_19_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1611_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_19_gram1612_run0 : Option (Grid 12) := box27686_19_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1612_run0_eq : (box27686_19_gram1611_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_19_gram1612_run0 := by decide +kernel

private theorem box27686_19_gram1612_run : box27686_19_gram1611_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_19_gram1612_run0 :=
  box27686_19_gram1612_run0_eq

private def box27686_19_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1612_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1612_left : Option (Grid 12) := box27686_19_gram1612_leftRows.map Grid.ofRows
private theorem box27686_19_gram1612_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1612_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1612_left := by decide +kernel

private def box27686_19_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1612_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1612_right : Option (Grid 12) := box27686_19_gram1612_rightRows.map Grid.ofRows
private theorem box27686_19_gram1612_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1612_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1612_right := by decide +kernel

private def box27686_19_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1612_left.bind (run row27686Orientation.signs 8 0x4031327032a79143a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1613_run0 : Option (Grid 12) := box27686_19_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1613_run0_eq : (box27686_19_gram1612_left.bind (run row27686Orientation.signs 8 0x4031327032a79143a072a37143717031)) = box27686_19_gram1613_run0 := by decide +kernel

private theorem box27686_19_gram1613_run : box27686_19_gram1612_left.bind (run row27686Orientation.signs 8 0x4031327032a79143a072a37143717031) = box27686_19_gram1613_run0 :=
  box27686_19_gram1613_run0_eq

private def box27686_19_gram1613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1613_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1613_left : Option (Grid 12) := box27686_19_gram1613_leftRows.map Grid.ofRows
private theorem box27686_19_gram1613_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1613_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1613_left := by decide +kernel

private def box27686_19_gram1613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1613_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1613_right : Option (Grid 12) := box27686_19_gram1613_rightRows.map Grid.ofRows
private theorem box27686_19_gram1613_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1613_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1613_right := by decide +kernel

private def box27686_19_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1613_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram1614_run0 : Option (Grid 12) := box27686_19_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1614_run0_eq : (box27686_19_gram1613_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371)) = box27686_19_gram1614_run0 := by decide +kernel

private theorem box27686_19_gram1614_run : box27686_19_gram1613_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371) = box27686_19_gram1614_run0 :=
  box27686_19_gram1614_run0_eq

private def box27686_19_gram1614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1614_run0 0 0 3 7 (94484908982472) false).map Grid.toRows)
private def box27686_19_gram1614_left : Option (Grid 12) := box27686_19_gram1614_leftRows.map Grid.ofRows
private theorem box27686_19_gram1614_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1614_run0 0 0 3 7 (94484908982472) false = box27686_19_gram1614_left := by decide +kernel

private def box27686_19_gram1614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1614_run0 0 0 3 7 (94484908982472) true).map Grid.toRows)
private def box27686_19_gram1614_right : Option (Grid 12) := box27686_19_gram1614_rightRows.map Grid.ofRows
private theorem box27686_19_gram1614_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1614_run0 0 0 3 7 (94484908982472) true = box27686_19_gram1614_right := by decide +kernel

private def box27686_19_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1614_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896756175957186217621984061a582739753a65376536352954184a02130632021a7849381939783a273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1615_run0 : Option (Grid 12) := box27686_19_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1615_run0_eq : (box27686_19_gram1614_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896756175957186217621984061a582739753a65376536352954184a02130632021a7849381939783a273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031)) = box27686_19_gram1615_run0 := by decide +kernel

private def box27686_19_gram1615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1615_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b896756175957186217621984061a5))).map Grid.toRows)
private def box27686_19_gram1615_run32 : Option (Grid 12) := box27686_19_gram1615_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1615_run32_eq : (box27686_19_gram1615_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b896756175957186217621984061a5)) = box27686_19_gram1615_run32 := by decide +kernel

private theorem box27686_19_gram1615_run : box27686_19_gram1614_left.bind (run row27686Orientation.signs 44 0x70627681608186b996b896756175957186217621984061a582739753a65376536352954184a02130632021a7849381939783a273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031) = box27686_19_gram1615_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x70627681608186b996b896756175957186217621984061a582739753a65376536352954184a02130632021a7849381939783a273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031 box27686_19_gram1615_run0_eq (box27686_19_gram1615_run32_eq)

def box27686_19_gram1615 : Tree 12 := .close 44 0x70627681608186b996b896756175957186217621984061a582739753a65376536352954184a02130632021a7849381939783a273527380739143403198a03270a94043a732a787a3a0738073a0726072a371537143717031
private theorem box27686_19_gram1615_checked : box27686_19_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1614_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1615_run (by decide +kernel)

private def box27686_19_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1614_right.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175957186217621984061a5975376a29541a62184a082a02130612021a784938573a2738073914332709740213043a732a787a3a073a0726072a371537170313270))).map Grid.toRows)
private def box27686_19_gram1616_run0 : Option (Grid 12) := box27686_19_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1616_run0_eq : (box27686_19_gram1614_right.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175957186217621984061a5975376a29541a62184a082a02130612021a784938573a2738073914332709740213043a732a787a3a073a0726072a371537170313270)) = box27686_19_gram1616_run0 := by decide +kernel

private def box27686_19_gram1616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1616_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967586756175))).map Grid.toRows)
private def box27686_19_gram1616_run32 : Option (Grid 12) := box27686_19_gram1616_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1616_run32_eq : (box27686_19_gram1616_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967586756175)) = box27686_19_gram1616_run32 := by decide +kernel

private theorem box27686_19_gram1616_run : box27686_19_gram1614_right.bind (run row27686Orientation.signs 38 0x826186b996b8967586756175957186217621984061a5975376a29541a62184a082a02130612021a784938573a2738073914332709740213043a732a787a3a073a0726072a371537170313270) = box27686_19_gram1616_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b8967586756175957186217621984061a5975376a29541a62184a082a02130612021a784938573a2738073914332709740213043a732a787a3a073a0726072a371537170313270 box27686_19_gram1616_run0_eq (box27686_19_gram1616_run32_eq)

def box27686_19_gram1616 : Tree 12 := .close 38 0x826186b996b8967586756175957186217621984061a5975376a29541a62184a082a02130612021a784938573a2738073914332709740213043a732a787a3a073a0726072a371537170313270
private theorem box27686_19_gram1616_checked : box27686_19_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1614_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1616_run (by decide +kernel)

def box27686_19_gram1614 : Tree 12 := .split 5 0x87a375a154a1a471a371 3 7 (94484908982472) box27686_19_gram1615 box27686_19_gram1616
private theorem box27686_19_gram1614_checked : box27686_19_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1613_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1614_run box27686_19_gram1614_left_eq box27686_19_gram1614_right_eq box27686_19_gram1615_checked box27686_19_gram1616_checked

private def box27686_19_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1613_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867587a385a3a3729571857186217621a32198a0a9402130321021a761a587a380a382739753a372a271a05195415031a6212130321021a75073615254715371a2715271213032a721a7a27375a1a471a371))).map Grid.toRows)
private def box27686_19_gram1617_run0 : Option (Grid 12) := box27686_19_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1617_run0_eq : (box27686_19_gram1613_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867587a385a3a3729571857186217621a32198a0a9402130321021a761a587a380a382739753a372a271a05195415031a6212130321021a75073615254715371a2715271213032a721a7a27375a1a471a371)) = box27686_19_gram1617_run0 := by decide +kernel

private def box27686_19_gram1617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1617_run0.bind (run row27686Orientation.signs 13 0x86b996b898b69675867587a385a3a3729571857186217621a321))).map Grid.toRows)
private def box27686_19_gram1617_run32 : Option (Grid 12) := box27686_19_gram1617_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1617_run32_eq : (box27686_19_gram1617_run0.bind (run row27686Orientation.signs 13 0x86b996b898b69675867587a385a3a3729571857186217621a321)) = box27686_19_gram1617_run32 := by decide +kernel

private theorem box27686_19_gram1617_run : box27686_19_gram1613_right.bind (run row27686Orientation.signs 45 0x86b996b898b69675867587a385a3a3729571857186217621a32198a0a9402130321021a761a587a380a382739753a372a271a05195415031a6212130321021a75073615254715371a2715271213032a721a7a27375a1a471a371) = box27686_19_gram1617_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b69675867587a385a3a3729571857186217621a32198a0a9402130321021a761a587a380a382739753a372a271a05195415031a6212130321021a75073615254715371a2715271213032a721a7a27375a1a471a371 box27686_19_gram1617_run0_eq (box27686_19_gram1617_run32_eq)

def box27686_19_gram1617 : Tree 12 := .close 45 0x86b996b898b69675867587a385a3a3729571857186217621a32198a0a9402130321021a761a587a380a382739753a372a271a05195415031a6212130321021a75073615254715371a2715271213032a721a7a27375a1a471a371
private theorem box27686_19_gram1617_checked : box27686_19_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1613_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1617_run (by decide +kernel)

def box27686_19_gram1613 : Tree 12 := .split 8 0x4031327032a79143a072a37143717031 1 10 (127148088925996) box27686_19_gram1614 box27686_19_gram1617
private theorem box27686_19_gram1613_checked : box27686_19_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1612_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1613_run box27686_19_gram1613_left_eq box27686_19_gram1613_right_eq box27686_19_gram1614_checked box27686_19_gram1617_checked

private def box27686_19_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1612_right.bind (run row27686Orientation.signs 32 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3726072a2712130321021a7a27332a097402130a2739753537195414031327043a732a7a974a0739143a07275a15471a3714371765197417031))).map Grid.toRows)
private def box27686_19_gram1618_run0 : Option (Grid 12) := box27686_19_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1618_run0_eq : (box27686_19_gram1612_right.bind (run row27686Orientation.signs 32 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3726072a2712130321021a7a27332a097402130a2739753537195414031327043a732a7a974a0739143a07275a15471a3714371765197417031)) = box27686_19_gram1618_run0 := by decide +kernel

private def box27686_19_gram1618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1618_run0.bind (run row27686Orientation.signs 32 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130))).map Grid.toRows)
private def box27686_19_gram1618_run32 : Option (Grid 12) := box27686_19_gram1618_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1618_run32_eq : (box27686_19_gram1618_run0.bind (run row27686Orientation.signs 32 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130)) = box27686_19_gram1618_run32 := by decide +kernel

private def box27686_19_gram1618_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1618_run32.bind (run row27686Orientation.signs 32 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3))).map Grid.toRows)
private def box27686_19_gram1618_run64 : Option (Grid 12) := box27686_19_gram1618_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1618_run64_eq : (box27686_19_gram1618_run32.bind (run row27686Orientation.signs 32 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3)) = box27686_19_gram1618_run64 := by decide +kernel

private def box27686_19_gram1618_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1618_run64.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_19_gram1618_run96 : Option (Grid 12) := box27686_19_gram1618_run96Rows.map Grid.ofRows
private theorem box27686_19_gram1618_run96_eq : (box27686_19_gram1618_run64.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_19_gram1618_run96 := by decide +kernel

private theorem box27686_19_gram1618_run : box27686_19_gram1612_right.bind (run row27686Orientation.signs 98 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3726072a2712130321021a7a27332a097402130a2739753537195414031327043a732a7a974a0739143a07275a15471a3714371765197417031) = box27686_19_gram1618_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3726072a2712130321021a7a27332a097402130a2739753537195414031327043a732a7a974a0739143a07275a15471a3714371765197417031 box27686_19_gram1618_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130 box27686_19_gram1618_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3 box27686_19_gram1618_run64_eq (box27686_19_gram1618_run96_eq)))

private def box27686_19_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1618_run96 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1618_left : Option (Grid 12) := box27686_19_gram1618_leftRows.map Grid.ofRows
private theorem box27686_19_gram1618_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1618_run96 0 0 1 10 (127148088925996) false = box27686_19_gram1618_left := by decide +kernel

private def box27686_19_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1618_run96 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1618_right : Option (Grid 12) := box27686_19_gram1618_rightRows.map Grid.ofRows
private theorem box27686_19_gram1618_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1618_run96 0 0 1 10 (127148088925996) true = box27686_19_gram1618_right := by decide +kernel

private def box27686_19_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1618_left.bind (run row27686Orientation.signs 3 0x826121303210))).map Grid.toRows)
private def box27686_19_gram1619_run0 : Option (Grid 12) := box27686_19_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1619_run0_eq : (box27686_19_gram1618_left.bind (run row27686Orientation.signs 3 0x826121303210)) = box27686_19_gram1619_run0 := by decide +kernel

private theorem box27686_19_gram1619_run : box27686_19_gram1618_left.bind (run row27686Orientation.signs 3 0x826121303210) = box27686_19_gram1619_run0 :=
  box27686_19_gram1619_run0_eq

def box27686_19_gram1619 : Tree 12 := .close 3 0x826121303210
private theorem box27686_19_gram1619_checked : box27686_19_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1618_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1619_run (by decide +kernel)

private def box27686_19_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1618_right.bind (run row27686Orientation.signs 3 0x826121303210))).map Grid.toRows)
private def box27686_19_gram1620_run0 : Option (Grid 12) := box27686_19_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1620_run0_eq : (box27686_19_gram1618_right.bind (run row27686Orientation.signs 3 0x826121303210)) = box27686_19_gram1620_run0 := by decide +kernel

private theorem box27686_19_gram1620_run : box27686_19_gram1618_right.bind (run row27686Orientation.signs 3 0x826121303210) = box27686_19_gram1620_run0 :=
  box27686_19_gram1620_run0_eq

def box27686_19_gram1620 : Tree 12 := .close 3 0x826121303210
private theorem box27686_19_gram1620_checked : box27686_19_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1618_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1620_run (by decide +kernel)

def box27686_19_gram1618 : Tree 12 := .split 98 0x86b996b821a798b661a5967582a3a27382738173a37287a1a6718671762198a0a9402130321021a7617587a3a2738173a0738073a37287a176212130321021a761a587a3a273a372a6212130321021a761a5a273a372a62121306120321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3726072a2712130321021a7a27332a097402130a2739753537195414031327043a732a7a974a0739143a07275a15471a3714371765197417031 1 10 (127148088925996) box27686_19_gram1619 box27686_19_gram1620
private theorem box27686_19_gram1618_checked : box27686_19_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1612_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1618_run box27686_19_gram1618_left_eq box27686_19_gram1618_right_eq box27686_19_gram1619_checked box27686_19_gram1620_checked

def box27686_19_gram1612 : Tree 12 := .split 2 0x43a7a371 1 7 (-35337628032461) box27686_19_gram1613 box27686_19_gram1618
private theorem box27686_19_gram1612_checked : box27686_19_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1611_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1612_run box27686_19_gram1612_left_eq box27686_19_gram1612_right_eq box27686_19_gram1613_checked box27686_19_gram1618_checked

private def box27686_19_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1611_right.bind (run row27686Orientation.signs 5 0x213032a7a273a3713270))).map Grid.toRows)
private def box27686_19_gram1621_run0 : Option (Grid 12) := box27686_19_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1621_run0_eq : (box27686_19_gram1611_right.bind (run row27686Orientation.signs 5 0x213032a7a273a3713270)) = box27686_19_gram1621_run0 := by decide +kernel

private theorem box27686_19_gram1621_run : box27686_19_gram1611_right.bind (run row27686Orientation.signs 5 0x213032a7a273a3713270) = box27686_19_gram1621_run0 :=
  box27686_19_gram1621_run0_eq

private def box27686_19_gram1621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1621_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1621_left : Option (Grid 12) := box27686_19_gram1621_leftRows.map Grid.ofRows
private theorem box27686_19_gram1621_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1621_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1621_left := by decide +kernel

private def box27686_19_gram1621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1621_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1621_right : Option (Grid 12) := box27686_19_gram1621_rightRows.map Grid.ofRows
private theorem box27686_19_gram1621_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1621_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1621_right := by decide +kernel

private def box27686_19_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1621_left.bind (run row27686Orientation.signs 13 0x21a7a271213053714371327043a732a75043a07275a1a3717031))).map Grid.toRows)
private def box27686_19_gram1622_run0 : Option (Grid 12) := box27686_19_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1622_run0_eq : (box27686_19_gram1621_left.bind (run row27686Orientation.signs 13 0x21a7a271213053714371327043a732a75043a07275a1a3717031)) = box27686_19_gram1622_run0 := by decide +kernel

private theorem box27686_19_gram1622_run : box27686_19_gram1621_left.bind (run row27686Orientation.signs 13 0x21a7a271213053714371327043a732a75043a07275a1a3717031) = box27686_19_gram1622_run0 :=
  box27686_19_gram1622_run0_eq

private def box27686_19_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1622_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1622_left : Option (Grid 12) := box27686_19_gram1622_leftRows.map Grid.ofRows
private theorem box27686_19_gram1622_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1622_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1622_left := by decide +kernel

private def box27686_19_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1622_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1622_right : Option (Grid 12) := box27686_19_gram1622_rightRows.map Grid.ofRows
private theorem box27686_19_gram1622_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1622_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1622_right := by decide +kernel

private def box27686_19_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1622_left.bind (run row27686Orientation.signs 32 0x96b898b696758671762198402130321086b921a7967561759571a271762184a098402130321021a761a5975376a2a271a05195415031a62184a097402130321021a780739143615252a154715371a27140312130321084a721a787a35273a07375a1a471a371a271))).map Grid.toRows)
private def box27686_19_gram1623_run0 : Option (Grid 12) := box27686_19_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1623_run0_eq : (box27686_19_gram1622_left.bind (run row27686Orientation.signs 32 0x96b898b696758671762198402130321086b921a7967561759571a271762184a098402130321021a761a5975376a2a271a05195415031a62184a097402130321021a780739143615252a154715371a27140312130321084a721a787a35273a07375a1a471a371a271)) = box27686_19_gram1623_run0 := by decide +kernel

private def box27686_19_gram1623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1623_run0.bind (run row27686Orientation.signs 20 0x96b898b696758671762198402130321086b921a7967561759571a271762184a098402130321021a7))).map Grid.toRows)
private def box27686_19_gram1623_run32 : Option (Grid 12) := box27686_19_gram1623_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1623_run32_eq : (box27686_19_gram1623_run0.bind (run row27686Orientation.signs 20 0x96b898b696758671762198402130321086b921a7967561759571a271762184a098402130321021a7)) = box27686_19_gram1623_run32 := by decide +kernel

private theorem box27686_19_gram1623_run : box27686_19_gram1622_left.bind (run row27686Orientation.signs 52 0x96b898b696758671762198402130321086b921a7967561759571a271762184a098402130321021a761a5975376a2a271a05195415031a62184a097402130321021a780739143615252a154715371a27140312130321084a721a787a35273a07375a1a471a371a271) = box27686_19_gram1623_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b696758671762198402130321086b921a7967561759571a271762184a098402130321021a761a5975376a2a271a05195415031a62184a097402130321021a780739143615252a154715371a27140312130321084a721a787a35273a07375a1a471a371a271 box27686_19_gram1623_run0_eq (box27686_19_gram1623_run32_eq)

def box27686_19_gram1623 : Tree 12 := .close 52 0x96b898b696758671762198402130321086b921a7967561759571a271762184a098402130321021a761a5975376a2a271a05195415031a62184a097402130321021a780739143615252a154715371a27140312130321084a721a787a35273a07375a1a471a371a271
private theorem box27686_19_gram1623_checked : box27686_19_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1622_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1623_run (by decide +kernel)

private def box27686_19_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1622_right.bind (run row27686Orientation.signs 8 0x21a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_19_gram1624_run0 : Option (Grid 12) := box27686_19_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1624_run0_eq : (box27686_19_gram1622_right.bind (run row27686Orientation.signs 8 0x21a7a2712130321032a721a7a371a271)) = box27686_19_gram1624_run0 := by decide +kernel

private theorem box27686_19_gram1624_run : box27686_19_gram1622_right.bind (run row27686Orientation.signs 8 0x21a7a2712130321032a721a7a371a271) = box27686_19_gram1624_run0 :=
  box27686_19_gram1624_run0_eq

def box27686_19_gram1624 : Tree 12 := .close 8 0x21a7a2712130321032a721a7a371a271
private theorem box27686_19_gram1624_checked : box27686_19_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1622_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1624_run (by decide +kernel)

def box27686_19_gram1622 : Tree 12 := .split 13 0x21a7a271213053714371327043a732a75043a07275a1a3717031 1 10 (127148088925996) box27686_19_gram1623 box27686_19_gram1624
private theorem box27686_19_gram1622_checked : box27686_19_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1621_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1622_run box27686_19_gram1622_left_eq box27686_19_gram1622_right_eq box27686_19_gram1623_checked box27686_19_gram1624_checked

private def box27686_19_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1621_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_19_gram1625_run0 : Option (Grid 12) := box27686_19_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1625_run0_eq : (box27686_19_gram1621_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_19_gram1625_run0 := by decide +kernel

private theorem box27686_19_gram1625_run : box27686_19_gram1621_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_19_gram1625_run0 :=
  box27686_19_gram1625_run0_eq

def box27686_19_gram1625 : Tree 12 := .close 15 0x21a7a273a372a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_19_gram1625_checked : box27686_19_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1621_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1625_run (by decide +kernel)

def box27686_19_gram1621 : Tree 12 := .split 5 0x213032a7a273a3713270 1 7 (-35337628032461) box27686_19_gram1622 box27686_19_gram1625
private theorem box27686_19_gram1621_checked : box27686_19_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1611_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1621_run box27686_19_gram1621_left_eq box27686_19_gram1621_right_eq box27686_19_gram1622_checked box27686_19_gram1625_checked

def box27686_19_gram1611 : Tree 12 := .split 2 0x54a1a471 3 7 (100432137046965) box27686_19_gram1612 box27686_19_gram1621
private theorem box27686_19_gram1611_checked : box27686_19_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1610_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1611_run box27686_19_gram1611_left_eq box27686_19_gram1611_right_eq box27686_19_gram1612_checked box27686_19_gram1621_checked

private def box27686_19_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1610_right.bind (run row27686Orientation.signs 12 0x2130327070a2a0515031534132a7a273504354a1a471a371))).map Grid.toRows)
private def box27686_19_gram1626_run0 : Option (Grid 12) := box27686_19_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1626_run0_eq : (box27686_19_gram1610_right.bind (run row27686Orientation.signs 12 0x2130327070a2a0515031534132a7a273504354a1a471a371)) = box27686_19_gram1626_run0 := by decide +kernel

private theorem box27686_19_gram1626_run : box27686_19_gram1610_right.bind (run row27686Orientation.signs 12 0x2130327070a2a0515031534132a7a273504354a1a471a371) = box27686_19_gram1626_run0 :=
  box27686_19_gram1626_run0_eq

private def box27686_19_gram1626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1626_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
private def box27686_19_gram1626_left : Option (Grid 12) := box27686_19_gram1626_leftRows.map Grid.ofRows
private theorem box27686_19_gram1626_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1626_run0 0 0 3 7 (100432137046965) false = box27686_19_gram1626_left := by decide +kernel

private def box27686_19_gram1626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1626_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
private def box27686_19_gram1626_right : Option (Grid 12) := box27686_19_gram1626_rightRows.map Grid.ofRows
private theorem box27686_19_gram1626_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1626_run0 0 0 3 7 (100432137046965) true = box27686_19_gram1626_right := by decide +kernel

private def box27686_19_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1626_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271))).map Grid.toRows)
private def box27686_19_gram1627_run0 : Option (Grid 12) := box27686_19_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1627_run0_eq : (box27686_19_gram1626_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271)) = box27686_19_gram1627_run0 := by decide +kernel

private theorem box27686_19_gram1627_run : box27686_19_gram1626_left.bind (run row27686Orientation.signs 12 0x312021a7a273a37232712130321032a721a7a273a3713271) = box27686_19_gram1627_run0 :=
  box27686_19_gram1627_run0_eq

def box27686_19_gram1627 : Tree 12 := .close 12 0x312021a7a273a37232712130321032a721a7a273a3713271
private theorem box27686_19_gram1627_checked : box27686_19_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1626_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1627_run (by decide +kernel)

private def box27686_19_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1626_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_19_gram1628_run0 : Option (Grid 12) := box27686_19_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1628_run0_eq : (box27686_19_gram1626_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371)) = box27686_19_gram1628_run0 := by decide +kernel

private theorem box27686_19_gram1628_run : box27686_19_gram1626_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371) = box27686_19_gram1628_run0 :=
  box27686_19_gram1628_run0_eq

def box27686_19_gram1628 : Tree 12 := .close 8 0x321021a7a273a3723271213032a7a371
private theorem box27686_19_gram1628_checked : box27686_19_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1626_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1628_run (by decide +kernel)

def box27686_19_gram1626 : Tree 12 := .split 12 0x2130327070a2a0515031534132a7a273504354a1a471a371 3 7 (100432137046965) box27686_19_gram1627 box27686_19_gram1628
private theorem box27686_19_gram1626_checked : box27686_19_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1610_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1626_run box27686_19_gram1626_left_eq box27686_19_gram1626_right_eq box27686_19_gram1627_checked box27686_19_gram1628_checked

def box27686_19_gram1610 : Tree 12 := .split 2 0x43717031 1 10 (138624396537688) box27686_19_gram1611 box27686_19_gram1626
theorem box27686_19_gram1610_checked : box27686_19_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1572_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1610_run box27686_19_gram1610_left_eq box27686_19_gram1610_right_eq box27686_19_gram1611_checked box27686_19_gram1626_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
