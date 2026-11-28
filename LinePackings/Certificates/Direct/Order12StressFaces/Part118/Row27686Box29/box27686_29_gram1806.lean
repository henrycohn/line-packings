module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1806_run : box27686_29_gram1792_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1792_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1792_right

private def box27686_29_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1792_right 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1806_left : Option (Grid 12) := box27686_29_gram1806_leftRows.map Grid.ofRows
private theorem box27686_29_gram1806_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1792_right 0 0 1 7 (-40357871039510) false = box27686_29_gram1806_left := by decide +kernel

private def box27686_29_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1792_right 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1806_right : Option (Grid 12) := box27686_29_gram1806_rightRows.map Grid.ofRows
private theorem box27686_29_gram1806_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1792_right 0 0 1 7 (-40357871039510) true = box27686_29_gram1806_right := by decide +kernel

private def box27686_29_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1806_left.bind (run row27686Orientation.signs 23 0x87a18193984084a053414031807376539143637254714371327084a743a787a3a073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1807_run0 : Option (Grid 12) := box27686_29_gram1807_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1807_run0_eq : (box27686_29_gram1806_left.bind (run row27686Orientation.signs 23 0x87a18193984084a053414031807376539143637254714371327084a743a787a3a073a07287a175a1a471a3717031)) = box27686_29_gram1807_run0 := by decide +kernel

private theorem box27686_29_gram1807_run : box27686_29_gram1806_left.bind (run row27686Orientation.signs 23 0x87a18193984084a053414031807376539143637254714371327084a743a787a3a073a07287a175a1a471a3717031) = box27686_29_gram1807_run0 :=
  box27686_29_gram1807_run0_eq

private def box27686_29_gram1807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1807_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram1807_left : Option (Grid 12) := box27686_29_gram1807_leftRows.map Grid.ofRows
private theorem box27686_29_gram1807_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1807_run0 0 0 3 7 (74241901894555) false = box27686_29_gram1807_left := by decide +kernel

private def box27686_29_gram1807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1807_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram1807_right : Option (Grid 12) := box27686_29_gram1807_rightRows.map Grid.ofRows
private theorem box27686_29_gram1807_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1807_run0 0 0 3 7 (74241901894555) true = box27686_29_gram1807_right := by decide +kernel

private def box27686_29_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1807_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984086b996b86175827387a184a1967186217621984061758193978382738073975387a184a19541762184a0984061a5819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram1808_run0 : Option (Grid 12) := box27686_29_gram1808_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1808_run0_eq : (box27686_29_gram1807_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984086b996b86175827387a184a1967186217621984061758193978382738073975387a184a19541762184a0984061a5819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270)) = box27686_29_gram1808_run0 := by decide +kernel

private def box27686_29_gram1808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1808_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b66175967186217621984086b996b86175827387a184a1967186217621984061758193978382738073))).map Grid.toRows)
private def box27686_29_gram1808_run32 : Option (Grid 12) := box27686_29_gram1808_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1808_run32_eq : (box27686_29_gram1808_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b66175967186217621984086b996b86175827387a184a1967186217621984061758193978382738073)) = box27686_29_gram1808_run32 := by decide +kernel

private theorem box27686_29_gram1808_run : box27686_29_gram1807_left.bind (run row27686Orientation.signs 56 0x826186b996b898b66175967186217621984086b996b86175827387a184a1967186217621984061758193978382738073975387a184a19541762184a0984061a5819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270) = box27686_29_gram1808_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x826186b996b898b66175967186217621984086b996b86175827387a184a1967186217621984061758193978382738073975387a184a19541762184a0984061a5819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270 box27686_29_gram1808_run0_eq (box27686_29_gram1808_run32_eq)

def box27686_29_gram1808 : Tree 12 := .close 56 0x826186b996b898b66175967186217621984086b996b86175827387a184a1967186217621984061758193978382738073975387a184a19541762184a0984061a5819321738073a653765391436352534140313270984084a743a787a384935273a07380736372a3715371437170313270
private theorem box27686_29_gram1808_checked : box27686_29_gram1808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1807_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1808_run (by decide +kernel)

private def box27686_29_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1807_right.bind (run row27686Orientation.signs 19 0x63528493819352732173403184a03270984084a743a787a3a07380736372a072a37153717031))).map Grid.toRows)
private def box27686_29_gram1809_run0 : Option (Grid 12) := box27686_29_gram1809_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1809_run0_eq : (box27686_29_gram1807_right.bind (run row27686Orientation.signs 19 0x63528493819352732173403184a03270984084a743a787a3a07380736372a072a37153717031)) = box27686_29_gram1809_run0 := by decide +kernel

private theorem box27686_29_gram1809_run : box27686_29_gram1807_right.bind (run row27686Orientation.signs 19 0x63528493819352732173403184a03270984084a743a787a3a07380736372a072a37153717031) = box27686_29_gram1809_run0 :=
  box27686_29_gram1809_run0_eq

private def box27686_29_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1809_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1809_left : Option (Grid 12) := box27686_29_gram1809_leftRows.map Grid.ofRows
private theorem box27686_29_gram1809_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1809_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1809_left := by decide +kernel

private def box27686_29_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1809_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1809_right : Option (Grid 12) := box27686_29_gram1809_rightRows.map Grid.ofRows
private theorem box27686_29_gram1809_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1809_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1809_right := by decide +kernel

private def box27686_29_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1809_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984061a587a3a98382738073a653765387a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1810_run0 : Option (Grid 12) := box27686_29_gram1810_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1810_run0_eq : (box27686_29_gram1809_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984061a587a3a98382738073a653765387a185a175a154a1a471a371)) = box27686_29_gram1810_run0 := by decide +kernel

private def box27686_29_gram1810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1810_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b69675617596719571))).map Grid.toRows)
private def box27686_29_gram1810_run32 : Option (Grid 12) := box27686_29_gram1810_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1810_run32_eq : (box27686_29_gram1810_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b69675617596719571)) = box27686_29_gram1810_run32 := by decide +kernel

private theorem box27686_29_gram1810_run : box27686_29_gram1809_left.bind (run row27686Orientation.signs 40 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984061a587a3a98382738073a653765387a185a175a154a1a471a371) = box27686_29_gram1810_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984061a587a3a98382738073a653765387a185a175a154a1a471a371 box27686_29_gram1810_run0_eq (box27686_29_gram1810_run32_eq)

def box27686_29_gram1810 : Tree 12 := .close 40 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984061a587a3a98382738073a653765387a185a175a154a1a471a371
private theorem box27686_29_gram1810_checked : box27686_29_gram1810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1809_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1810_run (by decide +kernel)

private def box27686_29_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1809_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984043a761a587a3a9838273a0738073a653765387a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1811_run0 : Option (Grid 12) := box27686_29_gram1811_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1811_run0_eq : (box27686_29_gram1809_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984043a761a587a3a9838273a0738073a653765387a185a175a184a154a1a471a371)) = box27686_29_gram1811_run0 := by decide +kernel

private def box27686_29_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1811_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b69675617596719571954186217621))).map Grid.toRows)
private def box27686_29_gram1811_run32 : Option (Grid 12) := box27686_29_gram1811_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1811_run32_eq : (box27686_29_gram1811_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b69675617596719571954186217621)) = box27686_29_gram1811_run32 := by decide +kernel

private theorem box27686_29_gram1811_run : box27686_29_gram1809_right.bind (run row27686Orientation.signs 43 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984043a761a587a3a9838273a0738073a653765387a185a175a184a154a1a471a371) = box27686_29_gram1811_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984043a761a587a3a9838273a0738073a653765387a185a175a184a154a1a471a371 box27686_29_gram1811_run0_eq (box27686_29_gram1811_run32_eq)

def box27686_29_gram1811 : Tree 12 := .close 43 0x826186b996b898b6967561759671957195418621762196b88675617598a38193978385738273975391435371954186217621a940984043a761a587a3a9838273a0738073a653765387a185a175a184a154a1a471a371
private theorem box27686_29_gram1811_checked : box27686_29_gram1811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1809_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1811_run (by decide +kernel)

def box27686_29_gram1809 : Tree 12 := .split 19 0x63528493819352732173403184a03270984084a743a787a3a07380736372a072a37153717031 1 10 (113703201419464) box27686_29_gram1810 box27686_29_gram1811
private theorem box27686_29_gram1809_checked : box27686_29_gram1809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1807_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1809_run box27686_29_gram1809_left_eq box27686_29_gram1809_right_eq box27686_29_gram1810_checked box27686_29_gram1811_checked

def box27686_29_gram1807 : Tree 12 := .split 23 0x87a18193984084a053414031807376539143637254714371327084a743a787a3a073a07287a175a1a471a3717031 3 7 (74241901894555) box27686_29_gram1808 box27686_29_gram1809
private theorem box27686_29_gram1807_checked : box27686_29_gram1807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1806_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1807_run box27686_29_gram1807_left_eq box27686_29_gram1807_right_eq box27686_29_gram1808_checked box27686_29_gram1809_checked

private def box27686_29_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1806_right.bind (run row27686Orientation.signs 6 0x6372327075a1a47176517031))).map Grid.toRows)
private def box27686_29_gram1812_run0 : Option (Grid 12) := box27686_29_gram1812_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1812_run0_eq : (box27686_29_gram1806_right.bind (run row27686Orientation.signs 6 0x6372327075a1a47176517031)) = box27686_29_gram1812_run0 := by decide +kernel

private theorem box27686_29_gram1812_run : box27686_29_gram1806_right.bind (run row27686Orientation.signs 6 0x6372327075a1a47176517031) = box27686_29_gram1812_run0 :=
  box27686_29_gram1812_run0_eq

private def box27686_29_gram1812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1812_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram1812_left : Option (Grid 12) := box27686_29_gram1812_leftRows.map Grid.ofRows
private theorem box27686_29_gram1812_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1812_run0 0 0 3 7 (74241901894555) false = box27686_29_gram1812_left := by decide +kernel

private def box27686_29_gram1812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1812_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram1812_right : Option (Grid 12) := box27686_29_gram1812_rightRows.map Grid.ofRows
private theorem box27686_29_gram1812_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1812_run0 0 0 3 7 (74241901894555) true = box27686_29_gram1812_right := by decide +kernel

private def box27686_29_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1812_left.bind (run row27686Orientation.signs 27 0x84a776216175817387a176216175762161a581732173a65376539143635287a140313270974043a787a35273a072a371537197317031))).map Grid.toRows)
private def box27686_29_gram1813_run0 : Option (Grid 12) := box27686_29_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1813_run0_eq : (box27686_29_gram1812_left.bind (run row27686Orientation.signs 27 0x84a776216175817387a176216175762161a581732173a65376539143635287a140313270974043a787a35273a072a371537197317031)) = box27686_29_gram1813_run0 := by decide +kernel

private theorem box27686_29_gram1813_run : box27686_29_gram1812_left.bind (run row27686Orientation.signs 27 0x84a776216175817387a176216175762161a581732173a65376539143635287a140313270974043a787a35273a072a371537197317031) = box27686_29_gram1813_run0 :=
  box27686_29_gram1813_run0_eq

private def box27686_29_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1813_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1813_left : Option (Grid 12) := box27686_29_gram1813_leftRows.map Grid.ofRows
private theorem box27686_29_gram1813_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1813_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1813_left := by decide +kernel

private def box27686_29_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1813_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1813_right : Option (Grid 12) := box27686_29_gram1813_rightRows.map Grid.ofRows
private theorem box27686_29_gram1813_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1813_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1813_right := by decide +kernel

private def box27686_29_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1813_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b69675978364816081984086b996b898b69675978380739753605287a184a186716471405195415031984096b864a561755273817380735073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1814_run0 : Option (Grid 12) := box27686_29_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1814_run0_eq : (box27686_29_gram1813_left.bind (run row27686Orientation.signs 32 0x6490648086b996b898b69675978364816081984086b996b898b69675978380739753605287a184a186716471405195415031984096b864a561755273817380735073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371)) = box27686_29_gram1814_run0 := by decide +kernel

private def box27686_29_gram1814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1814_run0.bind (run row27686Orientation.signs 22 0x6490648086b996b898b69675978364816081984086b996b898b69675978380739753605287a184a186716471))).map Grid.toRows)
private def box27686_29_gram1814_run32 : Option (Grid 12) := box27686_29_gram1814_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1814_run32_eq : (box27686_29_gram1814_run0.bind (run row27686Orientation.signs 22 0x6490648086b996b898b69675978364816081984086b996b898b69675978380739753605287a184a186716471)) = box27686_29_gram1814_run32 := by decide +kernel

private theorem box27686_29_gram1814_run : box27686_29_gram1813_left.bind (run row27686Orientation.signs 54 0x6490648086b996b898b69675978364816081984086b996b898b69675978380739753605287a184a186716471405195415031984096b864a561755273817380735073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371) = box27686_29_gram1814_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x6490648086b996b898b69675978364816081984086b996b898b69675978380739753605287a184a186716471405195415031984096b864a561755273817380735073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371 box27686_29_gram1814_run0_eq (box27686_29_gram1814_run32_eq)

def box27686_29_gram1814 : Tree 12 := .close 54 0x6490648086b996b898b69675978364816081984086b996b898b69675978380739753605287a184a186716471405195415031984096b864a561755273817380735073914387a184a196718671537140517621984043a7a675617581738073507387a175a184a154a1a471a371
private theorem box27686_29_gram1814_checked : box27686_29_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1813_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1814_run (by decide +kernel)

private def box27686_29_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1813_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175978387a186717621984086b996b898b696756175817321738073975387a184a1867140519541762132a0984096b86175a2738173217380735073914387a184a19671867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1815_run0 : Option (Grid 12) := box27686_29_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1815_run0_eq : (box27686_29_gram1813_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175978387a186717621984086b996b898b696756175817321738073975387a184a1867140519541762132a0984096b86175a2738173217380735073914387a184a19671867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371)) = box27686_29_gram1815_run0 := by decide +kernel

private def box27686_29_gram1815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1815_run0.bind (run row27686Orientation.signs 28 0x70627681608186b996b898b696756175978387a186717621984086b996b898b696756175817321738073975387a184a18671405195417621))).map Grid.toRows)
private def box27686_29_gram1815_run32 : Option (Grid 12) := box27686_29_gram1815_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1815_run32_eq : (box27686_29_gram1815_run0.bind (run row27686Orientation.signs 28 0x70627681608186b996b898b696756175978387a186717621984086b996b898b696756175817321738073975387a184a18671405195417621)) = box27686_29_gram1815_run32 := by decide +kernel

private theorem box27686_29_gram1815_run : box27686_29_gram1813_right.bind (run row27686Orientation.signs 60 0x70627681608186b996b898b696756175978387a186717621984086b996b898b696756175817321738073975387a184a1867140519541762132a0984096b86175a2738173217380735073914387a184a19671867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371) = box27686_29_gram1815_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x70627681608186b996b898b696756175978387a186717621984086b996b898b696756175817321738073975387a184a1867140519541762132a0984096b86175a2738173217380735073914387a184a19671867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371 box27686_29_gram1815_run0_eq (box27686_29_gram1815_run32_eq)

def box27686_29_gram1815 : Tree 12 := .close 60 0x70627681608186b996b898b696756175978387a186717621984086b996b898b696756175817321738073975387a184a1867140519541762132a0984096b86175a2738173217380735073914387a184a19671867153714031762132a0984084a743a7617587a3a2738173a073807387a175a154a1a471a371
private theorem box27686_29_gram1815_checked : box27686_29_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1813_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1815_run (by decide +kernel)

def box27686_29_gram1813 : Tree 12 := .split 27 0x84a776216175817387a176216175762161a581732173a65376539143635287a140313270974043a787a35273a072a371537197317031 1 10 (113703201419464) box27686_29_gram1814 box27686_29_gram1815
private theorem box27686_29_gram1813_checked : box27686_29_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1812_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1813_run box27686_29_gram1813_left_eq box27686_29_gram1813_right_eq box27686_29_gram1814_checked box27686_29_gram1815_checked

private def box27686_29_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1812_right.bind (run row27686Orientation.signs 22 0x76216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031))).map Grid.toRows)
private def box27686_29_gram1816_run0 : Option (Grid 12) := box27686_29_gram1816_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1816_run0_eq : (box27686_29_gram1812_right.bind (run row27686Orientation.signs 22 0x76216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031)) = box27686_29_gram1816_run0 := by decide +kernel

private theorem box27686_29_gram1816_run : box27686_29_gram1812_right.bind (run row27686Orientation.signs 22 0x76216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031) = box27686_29_gram1816_run0 :=
  box27686_29_gram1816_run0_eq

private def box27686_29_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1816_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1816_left : Option (Grid 12) := box27686_29_gram1816_leftRows.map Grid.ofRows
private theorem box27686_29_gram1816_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1816_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1816_left := by decide +kernel

private def box27686_29_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1816_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1816_right : Option (Grid 12) := box27686_29_gram1816_rightRows.map Grid.ofRows
private theorem box27686_29_gram1816_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1816_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1816_right := by decide +kernel

private def box27686_29_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1816_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a17681867163717621984086b996b898b696756175978381738073975387a184a18671405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1817_run0 : Option (Grid 12) := box27686_29_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1817_run0_eq : (box27686_29_gram1816_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a17681867163717621984086b996b898b696756175978381738073975387a184a18671405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a371)) = box27686_29_gram1817_run0 := by decide +kernel

private def box27686_29_gram1817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1817_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69675978387a17681867163717621984086b996b898b696756175978381738073975387a1))).map Grid.toRows)
private def box27686_29_gram1817_run32 : Option (Grid 12) := box27686_29_gram1817_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1817_run32_eq : (box27686_29_gram1817_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69675978387a17681867163717621984086b996b898b696756175978381738073975387a1)) = box27686_29_gram1817_run32 := by decide +kernel

private theorem box27686_29_gram1817_run : box27686_29_gram1816_left.bind (run row27686Orientation.signs 54 0x63b996b8b39898b69675978387a17681867163717621984086b996b898b696756175978381738073975387a184a18671405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a371) = box27686_29_gram1817_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b996b8b39898b69675978387a17681867163717621984086b996b898b696756175978381738073975387a184a18671405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a371 box27686_29_gram1817_run0_eq (box27686_29_gram1817_run32_eq)

def box27686_29_gram1817 : Tree 12 := .close 54 0x63b996b8b39898b69675978387a17681867163717621984086b996b898b696756175978381738073975387a184a18671405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a371
private theorem box27686_29_gram1817_checked : box27686_29_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1816_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1817_run (by decide +kernel)

private def box27686_29_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1816_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783984086b996b898b69675975384a1867163714051954176219840974096b861758173217380735073914387a184a1867153714051762132a0984084a7617587a3a2738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1818_run0 : Option (Grid 12) := box27686_29_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1818_run0_eq : (box27686_29_gram1816_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696759783984086b996b898b69675975384a1867163714051954176219840974096b861758173217380735073914387a184a1867153714051762132a0984084a7617587a3a2738173a0738073507387a175a154a150a1a471a371)) = box27686_29_gram1818_run0 := by decide +kernel

private def box27686_29_gram1818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1818_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696759783984086b996b898b69675975384a18671637140519541))).map Grid.toRows)
private def box27686_29_gram1818_run32 : Option (Grid 12) := box27686_29_gram1818_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1818_run32_eq : (box27686_29_gram1818_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696759783984086b996b898b69675975384a18671637140519541)) = box27686_29_gram1818_run32 := by decide +kernel

private theorem box27686_29_gram1818_run : box27686_29_gram1816_right.bind (run row27686Orientation.signs 49 0x63b996b8b39898b696759783984086b996b898b69675975384a1867163714051954176219840974096b861758173217380735073914387a184a1867153714051762132a0984084a7617587a3a2738173a0738073507387a175a154a150a1a471a371) = box27686_29_gram1818_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b696759783984086b996b898b69675975384a1867163714051954176219840974096b861758173217380735073914387a184a1867153714051762132a0984084a7617587a3a2738173a0738073507387a175a154a150a1a471a371 box27686_29_gram1818_run0_eq (box27686_29_gram1818_run32_eq)

def box27686_29_gram1818 : Tree 12 := .close 49 0x63b996b8b39898b696759783984086b996b898b69675975384a1867163714051954176219840974096b861758173217380735073914387a184a1867153714051762132a0984084a7617587a3a2738173a0738073507387a175a154a150a1a471a371
private theorem box27686_29_gram1818_checked : box27686_29_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1816_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1818_run (by decide +kernel)

def box27686_29_gram1816 : Tree 12 := .split 22 0x76216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031 1 10 (113703201419464) box27686_29_gram1817 box27686_29_gram1818
private theorem box27686_29_gram1816_checked : box27686_29_gram1816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1812_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1816_run box27686_29_gram1816_left_eq box27686_29_gram1816_right_eq box27686_29_gram1817_checked box27686_29_gram1818_checked

def box27686_29_gram1812 : Tree 12 := .split 6 0x6372327075a1a47176517031 3 7 (74241901894555) box27686_29_gram1813 box27686_29_gram1816
private theorem box27686_29_gram1812_checked : box27686_29_gram1812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1806_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1812_run box27686_29_gram1812_left_eq box27686_29_gram1812_right_eq box27686_29_gram1813_checked box27686_29_gram1816_checked

def box27686_29_gram1806 : Tree 12 := .split 0 0x0 1 7 (-40357871039510) box27686_29_gram1807 box27686_29_gram1812
theorem box27686_29_gram1806_checked : box27686_29_gram1806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1792_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1806_run box27686_29_gram1806_left_eq box27686_29_gram1806_right_eq box27686_29_gram1807_checked box27686_29_gram1812_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
