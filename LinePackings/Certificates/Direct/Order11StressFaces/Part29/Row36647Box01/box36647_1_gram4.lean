module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram3_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_1_gram4_run0 : Option (Grid 11) := box36647_1_gram4_run0Rows.map Grid.ofRows
private theorem box36647_1_gram4_run0_eq : (box36647_1_gram3_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_1_gram4_run0 := by decide +kernel

private theorem box36647_1_gram4_run : box36647_1_gram3_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_1_gram4_run0 :=
  box36647_1_gram4_run0_eq

private def box36647_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram4_run0 0 0 4 6 (-143241407212878) false).map Grid.toRows)
private def box36647_1_gram4_left : Option (Grid 11) := box36647_1_gram4_leftRows.map Grid.ofRows
private theorem box36647_1_gram4_left_eq : splitChild? row36647Orientation.signs box36647_1_gram4_run0 0 0 4 6 (-143241407212878) false = box36647_1_gram4_left := by decide +kernel

private def box36647_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram4_run0 0 0 4 6 (-143241407212878) true).map Grid.toRows)
private def box36647_1_gram4_right : Option (Grid 11) := box36647_1_gram4_rightRows.map Grid.ofRows
private theorem box36647_1_gram4_right_eq : splitChild? row36647Orientation.signs box36647_1_gram4_run0 0 0 4 6 (-143241407212878) true = box36647_1_gram4_right := by decide +kernel

private def box36647_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
private def box36647_1_gram5_run0 : Option (Grid 11) := box36647_1_gram5_run0Rows.map Grid.ofRows
private theorem box36647_1_gram5_run0_eq : (box36647_1_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_1_gram5_run0 := by decide +kernel

private theorem box36647_1_gram5_run : box36647_1_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_1_gram5_run0 :=
  box36647_1_gram5_run0_eq

private def box36647_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram5_run0 0 0 5 6 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram5_left : Option (Grid 11) := box36647_1_gram5_leftRows.map Grid.ofRows
private theorem box36647_1_gram5_left_eq : splitChild? row36647Orientation.signs box36647_1_gram5_run0 0 0 5 6 (39569293513950) false = box36647_1_gram5_left := by decide +kernel

private def box36647_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram5_run0 0 0 5 6 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram5_right : Option (Grid 11) := box36647_1_gram5_rightRows.map Grid.ofRows
private theorem box36647_1_gram5_right_eq : splitChild? row36647Orientation.signs box36647_1_gram5_run0 0 0 5 6 (39569293513950) true = box36647_1_gram5_right := by decide +kernel

private def box36647_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram5_left.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265426521656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_1_gram6_run0 : Option (Grid 11) := box36647_1_gram6_run0Rows.map Grid.ofRows
private theorem box36647_1_gram6_run0_eq : (box36647_1_gram5_left.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265426521656194915465a261a5a2659564)) = box36647_1_gram6_run0 := by decide +kernel

private def box36647_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram6_run0.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265))).map Grid.toRows)
private def box36647_1_gram6_run8 : Option (Grid 11) := box36647_1_gram6_run8Rows.map Grid.ofRows
private theorem box36647_1_gram6_run8_eq : (box36647_1_gram6_run0.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265)) = box36647_1_gram6_run8 := by decide +kernel

private def box36647_1_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram6_run8.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a2653120))).map Grid.toRows)
private def box36647_1_gram6_run16 : Option (Grid 11) := box36647_1_gram6_run16Rows.map Grid.ofRows
private theorem box36647_1_gram6_run16_eq : (box36647_1_gram6_run8.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a2653120)) = box36647_1_gram6_run16 := by decide +kernel

private theorem box36647_1_gram6_run : box36647_1_gram5_left.bind (run row36647Orientation.signs 24 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265426521656194915465a261a5a2659564) = box36647_1_gram6_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265426521656194915465a261a5a2659564 box36647_1_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265 box36647_1_gram6_run8_eq (box36647_1_gram6_run16_eq))

private def box36647_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram6_run16 0 0 4 5 (13651265089218) false).map Grid.toRows)
private def box36647_1_gram6_left : Option (Grid 11) := box36647_1_gram6_leftRows.map Grid.ofRows
private theorem box36647_1_gram6_left_eq : splitChild? row36647Orientation.signs box36647_1_gram6_run16 0 0 4 5 (13651265089218) false = box36647_1_gram6_left := by decide +kernel

private def box36647_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram6_run16 0 0 4 5 (13651265089218) true).map Grid.toRows)
private def box36647_1_gram6_right : Option (Grid 11) := box36647_1_gram6_rightRows.map Grid.ofRows
private theorem box36647_1_gram6_right_eq : splitChild? row36647Orientation.signs box36647_1_gram6_run16 0 0 4 5 (13651265089218) true = box36647_1_gram6_right := by decide +kernel

private def box36647_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram6_left.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6a984a964a4654265a165216561949154))).map Grid.toRows)
private def box36647_1_gram7_run0 : Option (Grid 11) := box36647_1_gram7_run0Rows.map Grid.ofRows
private theorem box36647_1_gram7_run0_eq : (box36647_1_gram6_left.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6a984a964a4654265a165216561949154)) = box36647_1_gram7_run0 := by decide +kernel

private def box36647_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram7_run0.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6))).map Grid.toRows)
private def box36647_1_gram7_run8 : Option (Grid 11) := box36647_1_gram7_run8Rows.map Grid.ofRows
private theorem box36647_1_gram7_run8_eq : (box36647_1_gram7_run0.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6)) = box36647_1_gram7_run8 := by decide +kernel

private def box36647_1_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram7_run8.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694))).map Grid.toRows)
private def box36647_1_gram7_run16 : Option (Grid 11) := box36647_1_gram7_run16Rows.map Grid.ofRows
private theorem box36647_1_gram7_run16_eq : (box36647_1_gram7_run8.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694)) = box36647_1_gram7_run16 := by decide +kernel

private def box36647_1_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram7_run16.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a38432747654))).map Grid.toRows)
private def box36647_1_gram7_run24 : Option (Grid 11) := box36647_1_gram7_run24Rows.map Grid.ofRows
private theorem box36647_1_gram7_run24_eq : (box36647_1_gram7_run16.bind (run row36647Orientation.signs 8 0x93a1a371a7313120321031a7a76571657694a38432747654)) = box36647_1_gram7_run24 := by decide +kernel

private def box36647_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram7_run24.bind (run row36647Orientation.signs 4 0x93a1a371a7313120))).map Grid.toRows)
private def box36647_1_gram7_run32 : Option (Grid 11) := box36647_1_gram7_run32Rows.map Grid.ofRows
private theorem box36647_1_gram7_run32_eq : (box36647_1_gram7_run24.bind (run row36647Orientation.signs 4 0x93a1a371a7313120)) = box36647_1_gram7_run32 := by decide +kernel

private theorem box36647_1_gram7_run : box36647_1_gram6_left.bind (run row36647Orientation.signs 36 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6a984a964a4654265a165216561949154) = box36647_1_gram7_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6a984a964a4654265a165216561949154 box36647_1_gram7_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6 box36647_1_gram7_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694 box36647_1_gram7_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x93a1a371a7313120321031a7a76571657694a38432747654 box36647_1_gram7_run24_eq (box36647_1_gram7_run32_eq))))

def box36647_1_gram7 : Tree 11 := .close 36 0x93a1a371a7313120321031a7a76571657694a384327476547254749293724372312043a892767694a38432747654725474924392937292a6a984a964a4654265a165216561949154
private theorem box36647_1_gram7_checked : box36647_1_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram7_run (by decide +kernel)

private def box36647_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram6_right.bind (run row36647Orientation.signs 6 0xa06260525021a46521654251))).map Grid.toRows)
private def box36647_1_gram8_run0 : Option (Grid 11) := box36647_1_gram8_run0Rows.map Grid.ofRows
private theorem box36647_1_gram8_run0_eq : (box36647_1_gram6_right.bind (run row36647Orientation.signs 6 0xa06260525021a46521654251)) = box36647_1_gram8_run0 := by decide +kernel

private theorem box36647_1_gram8_run : box36647_1_gram6_right.bind (run row36647Orientation.signs 6 0xa06260525021a46521654251) = box36647_1_gram8_run0 :=
  box36647_1_gram8_run0_eq

private def box36647_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram8_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram8_left : Option (Grid 11) := box36647_1_gram8_leftRows.map Grid.ofRows
private theorem box36647_1_gram8_left_eq : splitChild? row36647Orientation.signs box36647_1_gram8_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram8_left := by decide +kernel

private def box36647_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram8_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram8_right : Option (Grid 11) := box36647_1_gram8_rightRows.map Grid.ofRows
private theorem box36647_1_gram8_right_eq : splitChild? row36647Orientation.signs box36647_1_gram8_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram8_right := by decide +kernel

private def box36647_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram8_left.bind (run row36647Orientation.signs 8 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a67495a465426586a486946194a9649564))).map Grid.toRows)
private def box36647_1_gram9_run0 : Option (Grid 11) := box36647_1_gram9_run0Rows.map Grid.ofRows
private theorem box36647_1_gram9_run0_eq : (box36647_1_gram8_left.bind (run row36647Orientation.signs 8 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a67495a465426586a486946194a9649564)) = box36647_1_gram9_run0 := by decide +kernel

private def box36647_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram9_run0.bind (run row36647Orientation.signs 8 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a6))).map Grid.toRows)
private def box36647_1_gram9_run8 : Option (Grid 11) := box36647_1_gram9_run8Rows.map Grid.ofRows
private theorem box36647_1_gram9_run8_eq : (box36647_1_gram9_run0.bind (run row36647Orientation.signs 8 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a6)) = box36647_1_gram9_run8 := by decide +kernel

private def box36647_1_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram9_run8.bind (run row36647Orientation.signs 8 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6))).map Grid.toRows)
private def box36647_1_gram9_run16 : Option (Grid 11) := box36647_1_gram9_run16Rows.map Grid.ofRows
private theorem box36647_1_gram9_run16_eq : (box36647_1_gram9_run8.bind (run row36647Orientation.signs 8 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6)) = box36647_1_gram9_run16 := by decide +kernel

private def box36647_1_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram9_run16.bind (run row36647Orientation.signs 8 0x3210329882a6927676943184865476547254827387927492))).map Grid.toRows)
private def box36647_1_gram9_run24 : Option (Grid 11) := box36647_1_gram9_run24Rows.map Grid.ofRows
private theorem box36647_1_gram9_run24_eq : (box36647_1_gram9_run16.bind (run row36647Orientation.signs 8 0x3210329882a6927676943184865476547254827387927492)) = box36647_1_gram9_run24 := by decide +kernel

private def box36647_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram9_run24.bind (run row36647Orientation.signs 4 0x3210329882a69276))).map Grid.toRows)
private def box36647_1_gram9_run32 : Option (Grid 11) := box36647_1_gram9_run32Rows.map Grid.ofRows
private theorem box36647_1_gram9_run32_eq : (box36647_1_gram9_run24.bind (run row36647Orientation.signs 4 0x3210329882a69276)) = box36647_1_gram9_run32 := by decide +kernel

private theorem box36647_1_gram9_run : box36647_1_gram8_left.bind (run row36647Orientation.signs 36 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a67495a465426586a486946194a9649564) = box36647_1_gram9_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a67495a465426586a486946194a9649564 box36647_1_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a6 box36647_1_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6 box36647_1_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x3210329882a6927676943184865476547254827387927492 box36647_1_gram9_run24_eq (box36647_1_gram9_run32_eq))))

def box36647_1_gram9 : Tree 11 := .close 36 0x3210329882a692767694318486547654725482738792749243929372984282a985a692a682a681a6a984a964986486547254749285a692a67495a465426586a486946194a9649564
private theorem box36647_1_gram9_checked : box36647_1_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram9_run (by decide +kernel)

private def box36647_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram8_right.bind (run row36647Orientation.signs 8 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165216581946194a9649864956485649164))).map Grid.toRows)
private def box36647_1_gram10_run0 : Option (Grid 11) := box36647_1_gram10_run0Rows.map Grid.ofRows
private theorem box36647_1_gram10_run0_eq : (box36647_1_gram8_right.bind (run row36647Orientation.signs 8 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165216581946194a9649864956485649164)) = box36647_1_gram10_run0 := by decide +kernel

private def box36647_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram10_run0.bind (run row36647Orientation.signs 8 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165))).map Grid.toRows)
private def box36647_1_gram10_run8 : Option (Grid 11) := box36647_1_gram10_run8Rows.map Grid.ofRows
private theorem box36647_1_gram10_run8_eq : (box36647_1_gram10_run0.bind (run row36647Orientation.signs 8 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165)) = box36647_1_gram10_run8 := by decide +kernel

private def box36647_1_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram10_run8.bind (run row36647Orientation.signs 8 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961))).map Grid.toRows)
private def box36647_1_gram10_run16 : Option (Grid 11) := box36647_1_gram10_run16Rows.map Grid.ofRows
private theorem box36647_1_gram10_run16_eq : (box36647_1_gram10_run8.bind (run row36647Orientation.signs 8 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961)) = box36647_1_gram10_run16 := by decide +kernel

private def box36647_1_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram10_run16.bind (run row36647Orientation.signs 8 0x874287323270873082a980a99864926472547054708387927492))).map Grid.toRows)
private def box36647_1_gram10_run24 : Option (Grid 11) := box36647_1_gram10_run24Rows.map Grid.ofRows
private theorem box36647_1_gram10_run24_eq : (box36647_1_gram10_run16.bind (run row36647Orientation.signs 8 0x874287323270873082a980a99864926472547054708387927492)) = box36647_1_gram10_run24 := by decide +kernel

private def box36647_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram10_run24.bind (run row36647Orientation.signs 5 0x874287323270873082a9))).map Grid.toRows)
private def box36647_1_gram10_run32 : Option (Grid 11) := box36647_1_gram10_run32Rows.map Grid.ofRows
private theorem box36647_1_gram10_run32_eq : (box36647_1_gram10_run24.bind (run row36647Orientation.signs 5 0x874287323270873082a9)) = box36647_1_gram10_run32 := by decide +kernel

private theorem box36647_1_gram10_run : box36647_1_gram8_right.bind (run row36647Orientation.signs 37 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165216581946194a9649864956485649164) = box36647_1_gram10_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165216581946194a9649864956485649164 box36647_1_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165 box36647_1_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961 box36647_1_gram10_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x874287323270873082a980a99864926472547054708387927492 box36647_1_gram10_run24_eq (box36647_1_gram10_run32_eq))))

def box36647_1_gram10 : Tree 11 := .close 37 0x874287323270873082a980a998649264725470547083879274928092a0626052984286a190a160a1a961925140519041a021502182a54265a165216581946194a9649864956485649164
private theorem box36647_1_gram10_checked : box36647_1_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram10_run (by decide +kernel)

def box36647_1_gram8 : Tree 11 := .split 6 0xa06260525021a46521654251 4 6 (-169159435637610) box36647_1_gram9 box36647_1_gram10
private theorem box36647_1_gram8_checked : box36647_1_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram8_run box36647_1_gram8_left_eq box36647_1_gram8_right_eq box36647_1_gram9_checked box36647_1_gram10_checked

def box36647_1_gram6 : Tree 11 := .split 24 0x65a23210a26565a231203210a2653120321043a8a46565a2a45231203210a265426521656194915465a261a5a2659564 4 5 (13651265089218) box36647_1_gram7 box36647_1_gram8
private theorem box36647_1_gram6_checked : box36647_1_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram6_run box36647_1_gram6_left_eq box36647_1_gram6_right_eq box36647_1_gram7_checked box36647_1_gram8_checked

private def box36647_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram5_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_1_gram11_run0 : Option (Grid 11) := box36647_1_gram11_run0Rows.map Grid.ofRows
private theorem box36647_1_gram11_run0_eq : (box36647_1_gram5_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_1_gram11_run0 := by decide +kernel

private theorem box36647_1_gram11_run : box36647_1_gram5_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_1_gram11_run0 :=
  box36647_1_gram11_run0_eq

private def box36647_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram11_run0 0 0 4 5 (13651265089218) false).map Grid.toRows)
private def box36647_1_gram11_left : Option (Grid 11) := box36647_1_gram11_leftRows.map Grid.ofRows
private theorem box36647_1_gram11_left_eq : splitChild? row36647Orientation.signs box36647_1_gram11_run0 0 0 4 5 (13651265089218) false = box36647_1_gram11_left := by decide +kernel

private def box36647_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram11_run0 0 0 4 5 (13651265089218) true).map Grid.toRows)
private def box36647_1_gram11_right : Option (Grid 11) := box36647_1_gram11_rightRows.map Grid.ofRows
private theorem box36647_1_gram11_right_eq : splitChild? row36647Orientation.signs box36647_1_gram11_run0 0 0 4 5 (13651265089218) true = box36647_1_gram11_right := by decide +kernel

private def box36647_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_1_gram12_run0 : Option (Grid 11) := box36647_1_gram12_run0Rows.map Grid.ofRows
private theorem box36647_1_gram12_run0_eq : (box36647_1_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_1_gram12_run0 := by decide +kernel

private theorem box36647_1_gram12_run : box36647_1_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_1_gram12_run0 :=
  box36647_1_gram12_run0_eq

private def box36647_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram12_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram12_left : Option (Grid 11) := box36647_1_gram12_leftRows.map Grid.ofRows
private theorem box36647_1_gram12_left_eq : splitChild? row36647Orientation.signs box36647_1_gram12_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram12_left := by decide +kernel

private def box36647_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram12_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram12_right : Option (Grid 11) := box36647_1_gram12_rightRows.map Grid.ofRows
private theorem box36647_1_gram12_right_eq : splitChild? row36647Orientation.signs box36647_1_gram12_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram12_right := by decide +kernel

private def box36647_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram12_left.bind (run row36647Orientation.signs 8 0x85a6865485a682a6865485a686a186a5819485649154a4523120321042a621a6869461949564))).map Grid.toRows)
private def box36647_1_gram13_run0 : Option (Grid 11) := box36647_1_gram13_run0Rows.map Grid.ofRows
private theorem box36647_1_gram13_run0_eq : (box36647_1_gram12_left.bind (run row36647Orientation.signs 8 0x85a6865485a682a6865485a686a186a5819485649154a4523120321042a621a6869461949564)) = box36647_1_gram13_run0 := by decide +kernel

private def box36647_1_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram13_run0.bind (run row36647Orientation.signs 8 0x85a6865485a682a6865485a686a186a5819485649154))).map Grid.toRows)
private def box36647_1_gram13_run8 : Option (Grid 11) := box36647_1_gram13_run8Rows.map Grid.ofRows
private theorem box36647_1_gram13_run8_eq : (box36647_1_gram13_run0.bind (run row36647Orientation.signs 8 0x85a6865485a682a6865485a686a186a5819485649154)) = box36647_1_gram13_run8 := by decide +kernel

private def box36647_1_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram13_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_1_gram13_run16 : Option (Grid 11) := box36647_1_gram13_run16Rows.map Grid.ofRows
private theorem box36647_1_gram13_run16_eq : (box36647_1_gram13_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_1_gram13_run16 := by decide +kernel

private theorem box36647_1_gram13_run : box36647_1_gram12_left.bind (run row36647Orientation.signs 19 0x85a6865485a682a6865485a686a186a5819485649154a4523120321042a621a6869461949564) = box36647_1_gram13_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a682a6865485a686a186a5819485649154a4523120321042a621a6869461949564 box36647_1_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a682a6865485a686a186a5819485649154 box36647_1_gram13_run8_eq (box36647_1_gram13_run16_eq))

private def box36647_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram13_run16 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram13_left : Option (Grid 11) := box36647_1_gram13_leftRows.map Grid.ofRows
private theorem box36647_1_gram13_left_eq : splitChild? row36647Orientation.signs box36647_1_gram13_run16 0 0 5 6 (65487321938682) false = box36647_1_gram13_left := by decide +kernel

private def box36647_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram13_run16 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram13_right : Option (Grid 11) := box36647_1_gram13_rightRows.map Grid.ofRows
private theorem box36647_1_gram13_right_eq : splitChild? row36647Orientation.signs box36647_1_gram13_run16 0 0 5 6 (65487321938682) true = box36647_1_gram13_right := by decide +kernel

private def box36647_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram13_left.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276a465a265826542652165986485648654))).map Grid.toRows)
private def box36647_1_gram14_run0 : Option (Grid 11) := box36647_1_gram14_run0Rows.map Grid.ofRows
private theorem box36647_1_gram14_run0_eq : (box36647_1_gram13_left.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276a465a265826542652165986485648654)) = box36647_1_gram14_run0 := by decide +kernel

private def box36647_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram14_run0.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276))).map Grid.toRows)
private def box36647_1_gram14_run8 : Option (Grid 11) := box36647_1_gram14_run8Rows.map Grid.ofRows
private theorem box36647_1_gram14_run8_eq : (box36647_1_gram14_run0.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276)) = box36647_1_gram14_run8 := by decide +kernel

private def box36647_1_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram14_run8.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792))).map Grid.toRows)
private def box36647_1_gram14_run16 : Option (Grid 11) := box36647_1_gram14_run16Rows.map Grid.ofRows
private theorem box36647_1_gram14_run16_eq : (box36647_1_gram14_run8.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792)) = box36647_1_gram14_run16 := by decide +kernel

private def box36647_1_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram14_run16.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a986))).map Grid.toRows)
private def box36647_1_gram14_run24 : Option (Grid 11) := box36647_1_gram14_run24Rows.map Grid.ofRows
private theorem box36647_1_gram14_run24_eq : (box36647_1_gram14_run16.bind (run row36647Orientation.signs 8 0x93729351312032985397329792a682a6a986)) = box36647_1_gram14_run24 := by decide +kernel

private def box36647_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram14_run24.bind (run row36647Orientation.signs 1 0x9372))).map Grid.toRows)
private def box36647_1_gram14_run32 : Option (Grid 11) := box36647_1_gram14_run32Rows.map Grid.ofRows
private theorem box36647_1_gram14_run32_eq : (box36647_1_gram14_run24.bind (run row36647Orientation.signs 1 0x9372)) = box36647_1_gram14_run32 := by decide +kernel

private theorem box36647_1_gram14_run : box36647_1_gram13_left.bind (run row36647Orientation.signs 33 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276a465a265826542652165986485648654) = box36647_1_gram14_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276a465a265826542652165986485648654 box36647_1_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276 box36647_1_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792 box36647_1_gram14_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x93729351312032985397329792a682a6a986 box36647_1_gram14_run24_eq (box36647_1_gram14_run32_eq))))

def box36647_1_gram14 : Tree 11 := .close 33 0x93729351312032985397329792a682a6a9869586a984957498648654725482738792749293829372321085a682a692869276a465a265826542652165986485648654
private theorem box36647_1_gram14_checked : box36647_1_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram14_run (by decide +kernel)

private def box36647_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram13_right.bind (run row36647Orientation.signs 8 0x9283827387929372321092a682a6a984986486543120321085a6a465a2652165))).map Grid.toRows)
private def box36647_1_gram15_run0 : Option (Grid 11) := box36647_1_gram15_run0Rows.map Grid.ofRows
private theorem box36647_1_gram15_run0_eq : (box36647_1_gram13_right.bind (run row36647Orientation.signs 8 0x9283827387929372321092a682a6a984986486543120321085a6a465a2652165)) = box36647_1_gram15_run0 := by decide +kernel

private def box36647_1_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram15_run0.bind (run row36647Orientation.signs 8 0x9283827387929372321092a682a6a984))).map Grid.toRows)
private def box36647_1_gram15_run8 : Option (Grid 11) := box36647_1_gram15_run8Rows.map Grid.ofRows
private theorem box36647_1_gram15_run8_eq : (box36647_1_gram15_run0.bind (run row36647Orientation.signs 8 0x9283827387929372321092a682a6a984)) = box36647_1_gram15_run8 := by decide +kernel

private theorem box36647_1_gram15_run : box36647_1_gram13_right.bind (run row36647Orientation.signs 16 0x9283827387929372321092a682a6a984986486543120321085a6a465a2652165) = box36647_1_gram15_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x9283827387929372321092a682a6a984986486543120321085a6a465a2652165 box36647_1_gram15_run0_eq (box36647_1_gram15_run8_eq)

def box36647_1_gram15 : Tree 11 := .close 16 0x9283827387929372321092a682a6a984986486543120321085a6a465a2652165
private theorem box36647_1_gram15_checked : box36647_1_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram15_run (by decide +kernel)

def box36647_1_gram13 : Tree 11 := .split 19 0x85a6865485a682a6865485a686a186a5819485649154a4523120321042a621a6869461949564 5 6 (65487321938682) box36647_1_gram14 box36647_1_gram15
private theorem box36647_1_gram13_checked : box36647_1_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram13_run box36647_1_gram13_left_eq box36647_1_gram13_right_eq box36647_1_gram14_checked box36647_1_gram15_checked

private def box36647_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram12_right.bind (run row36647Orientation.signs 6 0x86a181946194986495649164))).map Grid.toRows)
private def box36647_1_gram16_run0 : Option (Grid 11) := box36647_1_gram16_run0Rows.map Grid.ofRows
private theorem box36647_1_gram16_run0_eq : (box36647_1_gram12_right.bind (run row36647Orientation.signs 6 0x86a181946194986495649164)) = box36647_1_gram16_run0 := by decide +kernel

private theorem box36647_1_gram16_run : box36647_1_gram12_right.bind (run row36647Orientation.signs 6 0x86a181946194986495649164) = box36647_1_gram16_run0 :=
  box36647_1_gram16_run0_eq

private def box36647_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram16_run0 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram16_left : Option (Grid 11) := box36647_1_gram16_leftRows.map Grid.ofRows
private theorem box36647_1_gram16_left_eq : splitChild? row36647Orientation.signs box36647_1_gram16_run0 0 0 5 6 (65487321938682) false = box36647_1_gram16_left := by decide +kernel

private def box36647_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram16_run0 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram16_right : Option (Grid 11) := box36647_1_gram16_rightRows.map Grid.ofRows
private theorem box36647_1_gram16_right_eq : splitChild? row36647Orientation.signs box36647_1_gram16_run0 0 0 5 6 (65487321938682) true = box36647_1_gram16_right := by decide +kernel

private def box36647_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram16_left.bind (run row36647Orientation.signs 8 0x9075957450747083879274928092904192a6a984a96498644051502182a5a465a265426521659564856491646152))).map Grid.toRows)
private def box36647_1_gram17_run0 : Option (Grid 11) := box36647_1_gram17_run0Rows.map Grid.ofRows
private theorem box36647_1_gram17_run0_eq : (box36647_1_gram16_left.bind (run row36647Orientation.signs 8 0x9075957450747083879274928092904192a6a984a96498644051502182a5a465a265426521659564856491646152)) = box36647_1_gram17_run0 := by decide +kernel

private def box36647_1_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram17_run0.bind (run row36647Orientation.signs 8 0x9075957450747083879274928092904192a6a984a96498644051502182a5))).map Grid.toRows)
private def box36647_1_gram17_run8 : Option (Grid 11) := box36647_1_gram17_run8Rows.map Grid.ofRows
private theorem box36647_1_gram17_run8_eq : (box36647_1_gram17_run0.bind (run row36647Orientation.signs 8 0x9075957450747083879274928092904192a6a984a96498644051502182a5)) = box36647_1_gram17_run8 := by decide +kernel

private def box36647_1_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram17_run8.bind (run row36647Orientation.signs 7 0x9075957450747083879274928092))).map Grid.toRows)
private def box36647_1_gram17_run16 : Option (Grid 11) := box36647_1_gram17_run16Rows.map Grid.ofRows
private theorem box36647_1_gram17_run16_eq : (box36647_1_gram17_run8.bind (run row36647Orientation.signs 7 0x9075957450747083879274928092)) = box36647_1_gram17_run16 := by decide +kernel

private theorem box36647_1_gram17_run : box36647_1_gram16_left.bind (run row36647Orientation.signs 23 0x9075957450747083879274928092904192a6a984a96498644051502182a5a465a265426521659564856491646152) = box36647_1_gram17_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x9075957450747083879274928092904192a6a984a96498644051502182a5a465a265426521659564856491646152 box36647_1_gram17_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x9075957450747083879274928092904192a6a984a96498644051502182a5 box36647_1_gram17_run8_eq (box36647_1_gram17_run16_eq))

def box36647_1_gram17 : Tree 11 := .close 23 0x9075957450747083879274928092904192a6a984a96498644051502182a5a465a265426521659564856491646152
private theorem box36647_1_gram17_checked : box36647_1_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram17_run (by decide +kernel)

private def box36647_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram16_right.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a185614051502185a681a621a6a465a265819491646152))).map Grid.toRows)
private def box36647_1_gram18_run0 : Option (Grid 11) := box36647_1_gram18_run0Rows.map Grid.ofRows
private theorem box36647_1_gram18_run0_eq : (box36647_1_gram16_right.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a185614051502185a681a621a6a465a265819491646152)) = box36647_1_gram18_run0 := by decide +kernel

private def box36647_1_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram18_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a1856140515021))).map Grid.toRows)
private def box36647_1_gram18_run8 : Option (Grid 11) := box36647_1_gram18_run8Rows.map Grid.ofRows
private theorem box36647_1_gram18_run8_eq : (box36647_1_gram18_run0.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a1856140515021)) = box36647_1_gram18_run8 := by decide +kernel

private def box36647_1_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram18_run8.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092709290418210421082a992a682a580658194))).map Grid.toRows)
private def box36647_1_gram18_run16 : Option (Grid 11) := box36647_1_gram18_run16Rows.map Grid.ofRows
private theorem box36647_1_gram18_run16_eq : (box36647_1_gram18_run8.bind (run row36647Orientation.signs 8 0x9075507470838073879274928092709290418210421082a992a682a580658194)) = box36647_1_gram18_run16 := by decide +kernel

private def box36647_1_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram18_run16.bind (run row36647Orientation.signs 8 0x90755074708380738792749280927092))).map Grid.toRows)
private def box36647_1_gram18_run24 : Option (Grid 11) := box36647_1_gram18_run24Rows.map Grid.ofRows
private theorem box36647_1_gram18_run24_eq : (box36647_1_gram18_run16.bind (run row36647Orientation.signs 8 0x90755074708380738792749280927092)) = box36647_1_gram18_run24 := by decide +kernel

private theorem box36647_1_gram18_run : box36647_1_gram16_right.bind (run row36647Orientation.signs 32 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a185614051502185a681a621a6a465a265819491646152) = box36647_1_gram18_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a185614051502185a681a621a6a465a265819491646152 box36647_1_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a1856140515021 box36647_1_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x9075507470838073879274928092709290418210421082a992a682a580658194 box36647_1_gram18_run16_eq (box36647_1_gram18_run24_eq)))

def box36647_1_gram18 : Tree 11 := .close 32 0x9075507470838073879274928092709290418210421082a992a682a580658194a984a9649864605286a185614051502185a681a621a6a465a265819491646152
private theorem box36647_1_gram18_checked : box36647_1_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram18_run (by decide +kernel)

def box36647_1_gram16 : Tree 11 := .split 6 0x86a181946194986495649164 5 6 (65487321938682) box36647_1_gram17 box36647_1_gram18
private theorem box36647_1_gram16_checked : box36647_1_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram16_run box36647_1_gram16_left_eq box36647_1_gram16_right_eq box36647_1_gram17_checked box36647_1_gram18_checked

def box36647_1_gram12 : Tree 11 := .split 2 0x9154a451 4 6 (-169159435637610) box36647_1_gram13 box36647_1_gram16
private theorem box36647_1_gram12_checked : box36647_1_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram12_run box36647_1_gram12_left_eq box36647_1_gram12_right_eq box36647_1_gram13_checked box36647_1_gram16_checked

private def box36647_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram11_right.bind (run row36647Orientation.signs 8 0xa45242a69154a45242a69564a4524251))).map Grid.toRows)
private def box36647_1_gram19_run0 : Option (Grid 11) := box36647_1_gram19_run0Rows.map Grid.ofRows
private theorem box36647_1_gram19_run0_eq : (box36647_1_gram11_right.bind (run row36647Orientation.signs 8 0xa45242a69154a45242a69564a4524251)) = box36647_1_gram19_run0 := by decide +kernel

private theorem box36647_1_gram19_run : box36647_1_gram11_right.bind (run row36647Orientation.signs 8 0xa45242a69154a45242a69564a4524251) = box36647_1_gram19_run0 :=
  box36647_1_gram19_run0_eq

private def box36647_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram19_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram19_left : Option (Grid 11) := box36647_1_gram19_leftRows.map Grid.ofRows
private theorem box36647_1_gram19_left_eq : splitChild? row36647Orientation.signs box36647_1_gram19_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram19_left := by decide +kernel

private def box36647_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram19_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram19_right : Option (Grid 11) := box36647_1_gram19_rightRows.map Grid.ofRows
private theorem box36647_1_gram19_right_eq : splitChild? row36647Orientation.signs box36647_1_gram19_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram19_right := by decide +kernel

private def box36647_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram19_left.bind (run row36647Orientation.signs 5 0x85649154869461949564))).map Grid.toRows)
private def box36647_1_gram20_run0 : Option (Grid 11) := box36647_1_gram20_run0Rows.map Grid.ofRows
private theorem box36647_1_gram20_run0_eq : (box36647_1_gram19_left.bind (run row36647Orientation.signs 5 0x85649154869461949564)) = box36647_1_gram20_run0 := by decide +kernel

private theorem box36647_1_gram20_run : box36647_1_gram19_left.bind (run row36647Orientation.signs 5 0x85649154869461949564) = box36647_1_gram20_run0 :=
  box36647_1_gram20_run0_eq

private def box36647_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram20_run0 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram20_left : Option (Grid 11) := box36647_1_gram20_leftRows.map Grid.ofRows
private theorem box36647_1_gram20_left_eq : splitChild? row36647Orientation.signs box36647_1_gram20_run0 0 0 5 6 (65487321938682) false = box36647_1_gram20_left := by decide +kernel

private def box36647_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram20_run0 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram20_right : Option (Grid 11) := box36647_1_gram20_rightRows.map Grid.ofRows
private theorem box36647_1_gram20_right_eq : splitChild? row36647Orientation.signs box36647_1_gram20_run0 0 0 5 6 (65487321938682) true = box36647_1_gram20_right := by decide +kernel

private def box36647_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram20_left.bind (run row36647Orientation.signs 8 0x321085a686543120321085a6865485a68654925450213120321085a686a57495a26542652165956485646152))).map Grid.toRows)
private def box36647_1_gram21_run0 : Option (Grid 11) := box36647_1_gram21_run0Rows.map Grid.ofRows
private theorem box36647_1_gram21_run0_eq : (box36647_1_gram20_left.bind (run row36647Orientation.signs 8 0x321085a686543120321085a6865485a68654925450213120321085a686a57495a26542652165956485646152)) = box36647_1_gram21_run0 := by decide +kernel

private def box36647_1_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram21_run0.bind (run row36647Orientation.signs 8 0x321085a686543120321085a6865485a68654925450213120321085a6))).map Grid.toRows)
private def box36647_1_gram21_run8 : Option (Grid 11) := box36647_1_gram21_run8Rows.map Grid.ofRows
private theorem box36647_1_gram21_run8_eq : (box36647_1_gram21_run0.bind (run row36647Orientation.signs 8 0x321085a686543120321085a6865485a68654925450213120321085a6)) = box36647_1_gram21_run8 := by decide +kernel

private def box36647_1_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram21_run8.bind (run row36647Orientation.signs 6 0x321085a686543120321085a6))).map Grid.toRows)
private def box36647_1_gram21_run16 : Option (Grid 11) := box36647_1_gram21_run16Rows.map Grid.ofRows
private theorem box36647_1_gram21_run16_eq : (box36647_1_gram21_run8.bind (run row36647Orientation.signs 6 0x321085a686543120321085a6)) = box36647_1_gram21_run16 := by decide +kernel

private theorem box36647_1_gram21_run : box36647_1_gram20_left.bind (run row36647Orientation.signs 22 0x321085a686543120321085a6865485a68654925450213120321085a686a57495a26542652165956485646152) = box36647_1_gram21_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x321085a686543120321085a6865485a68654925450213120321085a686a57495a26542652165956485646152 box36647_1_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x321085a686543120321085a6865485a68654925450213120321085a6 box36647_1_gram21_run8_eq (box36647_1_gram21_run16_eq))

private def box36647_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram21_run16 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram21_left : Option (Grid 11) := box36647_1_gram21_leftRows.map Grid.ofRows
private theorem box36647_1_gram21_left_eq : splitChild? row36647Orientation.signs box36647_1_gram21_run16 0 0 4 5 (26610279301584) false = box36647_1_gram21_left := by decide +kernel

private def box36647_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram21_run16 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram21_right : Option (Grid 11) := box36647_1_gram21_rightRows.map Grid.ofRows
private theorem box36647_1_gram21_right_eq : splitChild? row36647Orientation.signs box36647_1_gram21_run16 0 0 4 5 (26610279301584) true = box36647_1_gram21_right := by decide +kernel

private def box36647_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram21_left.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a46542657694986495648654765492547254749242514051))).map Grid.toRows)
private def box36647_1_gram22_run0 : Option (Grid 11) := box36647_1_gram22_run0Rows.map Grid.ofRows
private theorem box36647_1_gram22_run0_eq : (box36647_1_gram21_left.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a46542657694986495648654765492547254749242514051)) = box36647_1_gram22_run0 := by decide +kernel

private def box36647_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram22_run0.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a465426576949864))).map Grid.toRows)
private def box36647_1_gram22_run8 : Option (Grid 11) := box36647_1_gram22_run8Rows.map Grid.ofRows
private theorem box36647_1_gram22_run8_eq : (box36647_1_gram22_run0.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a465426576949864)) = box36647_1_gram22_run8 := by decide +kernel

private def box36647_1_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram22_run8.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492))).map Grid.toRows)
private def box36647_1_gram22_run16 : Option (Grid 11) := box36647_1_gram22_run16Rows.map Grid.ofRows
private theorem box36647_1_gram22_run16_eq : (box36647_1_gram22_run8.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492)) = box36647_1_gram22_run16 := by decide +kernel

private def box36647_1_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram22_run16.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986))).map Grid.toRows)
private def box36647_1_gram22_run24 : Option (Grid 11) := box36647_1_gram22_run24Rows.map Grid.ofRows
private theorem box36647_1_gram22_run24_eq : (box36647_1_gram22_run16.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274924392809293729072904192a682a6a986)) = box36647_1_gram22_run24 := by decide +kernel

private def box36647_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram22_run24.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492))).map Grid.toRows)
private def box36647_1_gram22_run32 : Option (Grid 11) := box36647_1_gram22_run32Rows.map Grid.ofRows
private theorem box36647_1_gram22_run32_eq : (box36647_1_gram22_run24.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492)) = box36647_1_gram22_run32 := by decide +kernel

private def box36647_1_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram22_run32.bind (run row36647Orientation.signs 1 0x1075))).map Grid.toRows)
private def box36647_1_gram22_run40 : Option (Grid 11) := box36647_1_gram22_run40Rows.map Grid.ofRows
private theorem box36647_1_gram22_run40_eq : (box36647_1_gram22_run32.bind (run row36647Orientation.signs 1 0x1075)) = box36647_1_gram22_run40 := by decide +kernel

private theorem box36647_1_gram22_run : box36647_1_gram21_left.bind (run row36647Orientation.signs 41 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a46542657694986495648654765492547254749242514051) = box36647_1_gram22_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a46542657694986495648654765492547254749242514051 box36647_1_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a465426576949864 box36647_1_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492 box36647_1_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x1075507471547054708340838073879274924392809293729072904192a682a6a986 box36647_1_gram22_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x107550747154705470834083807387927492 box36647_1_gram22_run32_eq (box36647_1_gram22_run40_eq)))))

def box36647_1_gram22 : Tree 11 := .close 41 0x1075507471547054708340838073879274924392809293729072904192a682a6a986a9849864865472549154708382737492804185a681a68796a46542657694986495648654765492547254749242514051
private theorem box36647_1_gram22_checked : box36647_1_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram22_run (by decide +kernel)

private def box36647_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram21_right.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681a672547492426592547254615474924251))).map Grid.toRows)
private def box36647_1_gram23_run0 : Option (Grid 11) := box36647_1_gram23_run0Rows.map Grid.ofRows
private theorem box36647_1_gram23_run0_eq : (box36647_1_gram21_right.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681a672547492426592547254615474924251)) = box36647_1_gram23_run0 := by decide +kernel

private def box36647_1_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram23_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681a6))).map Grid.toRows)
private def box36647_1_gram23_run8 : Option (Grid 11) := box36647_1_gram23_run8Rows.map Grid.ofRows
private theorem box36647_1_gram23_run8_eq : (box36647_1_gram23_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681a6)) = box36647_1_gram23_run8 := by decide +kernel

private theorem box36647_1_gram23_run : box36647_1_gram21_right.bind (run row36647Orientation.signs 16 0x32103284318482734372874282a681a672547492426592547254615474924251) = box36647_1_gram23_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x32103284318482734372874282a681a672547492426592547254615474924251 box36647_1_gram23_run0_eq (box36647_1_gram23_run8_eq)

def box36647_1_gram23 : Tree 11 := .close 16 0x32103284318482734372874282a681a672547492426592547254615474924251
private theorem box36647_1_gram23_checked : box36647_1_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram23_run (by decide +kernel)

def box36647_1_gram21 : Tree 11 := .split 22 0x321085a686543120321085a6865485a68654925450213120321085a686a57495a26542652165956485646152 4 5 (26610279301584) box36647_1_gram22 box36647_1_gram23
private theorem box36647_1_gram21_checked : box36647_1_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram21_run box36647_1_gram21_left_eq box36647_1_gram21_right_eq box36647_1_gram22_checked box36647_1_gram23_checked

private def box36647_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram20_right.bind (run row36647Orientation.signs 8 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a421543120321042a6a465a26521656152))).map Grid.toRows)
private def box36647_1_gram24_run0 : Option (Grid 11) := box36647_1_gram24_run0Rows.map Grid.ofRows
private theorem box36647_1_gram24_run0_eq : (box36647_1_gram20_right.bind (run row36647Orientation.signs 8 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a421543120321042a6a465a26521656152)) = box36647_1_gram24_run0 := by decide +kernel

private def box36647_1_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram24_run0.bind (run row36647Orientation.signs 8 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a4))).map Grid.toRows)
private def box36647_1_gram24_run8 : Option (Grid 11) := box36647_1_gram24_run8Rows.map Grid.ofRows
private theorem box36647_1_gram24_run8_eq : (box36647_1_gram24_run0.bind (run row36647Orientation.signs 8 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a4)) = box36647_1_gram24_run8 := by decide +kernel

private def box36647_1_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram24_run8.bind (run row36647Orientation.signs 8 0x85a686548230321085a6865480413120321085a6))).map Grid.toRows)
private def box36647_1_gram24_run16 : Option (Grid 11) := box36647_1_gram24_run16Rows.map Grid.ofRows
private theorem box36647_1_gram24_run16_eq : (box36647_1_gram24_run8.bind (run row36647Orientation.signs 8 0x85a686548230321085a6865480413120321085a6)) = box36647_1_gram24_run16 := by decide +kernel

private def box36647_1_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram24_run16.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_1_gram24_run24 : Option (Grid 11) := box36647_1_gram24_run24Rows.map Grid.ofRows
private theorem box36647_1_gram24_run24_eq : (box36647_1_gram24_run16.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_1_gram24_run24 := by decide +kernel

private theorem box36647_1_gram24_run : box36647_1_gram20_right.bind (run row36647Orientation.signs 26 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a421543120321042a6a465a26521656152) = box36647_1_gram24_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a421543120321042a6a465a26521656152 box36647_1_gram24_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a4 box36647_1_gram24_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a686548230321085a6865480413120321085a6 box36647_1_gram24_run16_eq (box36647_1_gram24_run24_eq)))

private def box36647_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram24_run24 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram24_left : Option (Grid 11) := box36647_1_gram24_leftRows.map Grid.ofRows
private theorem box36647_1_gram24_left_eq : splitChild? row36647Orientation.signs box36647_1_gram24_run24 0 0 4 5 (26610279301584) false = box36647_1_gram24_left := by decide +kernel

private def box36647_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram24_run24 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram24_right : Option (Grid 11) := box36647_1_gram24_rightRows.map Grid.ofRows
private theorem box36647_1_gram24_right_eq : splitChild? row36647Orientation.signs box36647_1_gram24_run24 0 0 4 5 (26610279301584) true = box36647_1_gram24_right := by decide +kernel

private def box36647_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram24_left.bind (run row36647Orientation.signs 8 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a98498648564865461542154a45242514051))).map Grid.toRows)
private def box36647_1_gram25_run0 : Option (Grid 11) := box36647_1_gram25_run0Rows.map Grid.ofRows
private theorem box36647_1_gram25_run0_eq : (box36647_1_gram24_left.bind (run row36647Orientation.signs 8 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a98498648564865461542154a45242514051)) = box36647_1_gram25_run0 := by decide +kernel

private def box36647_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram25_run0.bind (run row36647Orientation.signs 8 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a984))).map Grid.toRows)
private def box36647_1_gram25_run8 : Option (Grid 11) := box36647_1_gram25_run8Rows.map Grid.ofRows
private theorem box36647_1_gram25_run8_eq : (box36647_1_gram25_run0.bind (run row36647Orientation.signs 8 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a984)) = box36647_1_gram25_run8 := by decide +kernel

private def box36647_1_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram25_run8.bind (run row36647Orientation.signs 8 0x837287328230329792a6a984875472548054749293828041))).map Grid.toRows)
private def box36647_1_gram25_run16 : Option (Grid 11) := box36647_1_gram25_run16Rows.map Grid.ofRows
private theorem box36647_1_gram25_run16_eq : (box36647_1_gram25_run8.bind (run row36647Orientation.signs 8 0x837287328230329792a6a984875472548054749293828041)) = box36647_1_gram25_run16 := by decide +kernel

private def box36647_1_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram25_run16.bind (run row36647Orientation.signs 4 0x8372873282303297))).map Grid.toRows)
private def box36647_1_gram25_run24 : Option (Grid 11) := box36647_1_gram25_run24Rows.map Grid.ofRows
private theorem box36647_1_gram25_run24_eq : (box36647_1_gram25_run16.bind (run row36647Orientation.signs 4 0x8372873282303297)) = box36647_1_gram25_run24 := by decide +kernel

private theorem box36647_1_gram25_run : box36647_1_gram24_left.bind (run row36647Orientation.signs 28 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a98498648564865461542154a45242514051) = box36647_1_gram25_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a98498648564865461542154a45242514051 box36647_1_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a984 box36647_1_gram25_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x837287328230329792a6a984875472548054749293828041 box36647_1_gram25_run16_eq (box36647_1_gram25_run24_eq)))

def box36647_1_gram25 : Tree 11 := .close 28 0x837287328230329792a6a984875472548054749293828041502185a692a682a681a6a4654265a98498648564865461542154a45242514051
private theorem box36647_1_gram25_checked : box36647_1_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram25_run (by decide +kernel)

private def box36647_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram24_right.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a45260514051502182a681a64265615421544251))).map Grid.toRows)
private def box36647_1_gram26_run0 : Option (Grid 11) := box36647_1_gram26_run0Rows.map Grid.ofRows
private theorem box36647_1_gram26_run0_eq : (box36647_1_gram24_right.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a45260514051502182a681a64265615421544251)) = box36647_1_gram26_run0 := by decide +kernel

private def box36647_1_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram26_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a4526051))).map Grid.toRows)
private def box36647_1_gram26_run8 : Option (Grid 11) := box36647_1_gram26_run8Rows.map Grid.ofRows
private theorem box36647_1_gram26_run8_eq : (box36647_1_gram26_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a4526051)) = box36647_1_gram26_run8 := by decide +kernel

private def box36647_1_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram26_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842408180415021821092a68065))).map Grid.toRows)
private def box36647_1_gram26_run16 : Option (Grid 11) := box36647_1_gram26_run16Rows.map Grid.ofRows
private theorem box36647_1_gram26_run16_eq : (box36647_1_gram26_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842408180415021821092a68065)) = box36647_1_gram26_run16 := by decide +kernel

private def box36647_1_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram26_run16.bind (run row36647Orientation.signs 6 0x721072547154705470838792))).map Grid.toRows)
private def box36647_1_gram26_run24 : Option (Grid 11) := box36647_1_gram26_run24Rows.map Grid.ofRows
private theorem box36647_1_gram26_run24_eq : (box36647_1_gram26_run16.bind (run row36647Orientation.signs 6 0x721072547154705470838792)) = box36647_1_gram26_run24 := by decide +kernel

private theorem box36647_1_gram26_run : box36647_1_gram24_right.bind (run row36647Orientation.signs 30 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a45260514051502182a681a64265615421544251) = box36647_1_gram26_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a45260514051502182a681a64265615421544251 box36647_1_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a4526051 box36647_1_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x72107254715470547083879274929842408180415021821092a68065 box36647_1_gram26_run16_eq (box36647_1_gram26_run24_eq)))

def box36647_1_gram26 : Tree 11 := .close 30 0x72107254715470547083879274929842408180415021821092a680658194a9849864916481542154a45260514051502182a681a64265615421544251
private theorem box36647_1_gram26_checked : box36647_1_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram26_run (by decide +kernel)

def box36647_1_gram24 : Tree 11 := .split 26 0x85a686548230321085a6865480413120321085a68654405150213120321085a681a686a421543120321042a6a465a26521656152 4 5 (26610279301584) box36647_1_gram25 box36647_1_gram26
private theorem box36647_1_gram24_checked : box36647_1_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram24_run box36647_1_gram24_left_eq box36647_1_gram24_right_eq box36647_1_gram25_checked box36647_1_gram26_checked

def box36647_1_gram20 : Tree 11 := .split 5 0x85649154869461949564 5 6 (65487321938682) box36647_1_gram21 box36647_1_gram24
private theorem box36647_1_gram20_checked : box36647_1_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram20_run box36647_1_gram20_left_eq box36647_1_gram20_right_eq box36647_1_gram21_checked box36647_1_gram24_checked

private def box36647_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram19_right.bind (run row36647Orientation.signs 8 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a842a621a6a46581946194986491646154))).map Grid.toRows)
private def box36647_1_gram27_run0 : Option (Grid 11) := box36647_1_gram27_run0Rows.map Grid.ofRows
private theorem box36647_1_gram27_run0_eq : (box36647_1_gram19_right.bind (run row36647Orientation.signs 8 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a842a621a6a46581946194986491646154)) = box36647_1_gram27_run0 := by decide +kernel

private def box36647_1_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram27_run0.bind (run row36647Orientation.signs 8 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a8))).map Grid.toRows)
private def box36647_1_gram27_run8 : Option (Grid 11) := box36647_1_gram27_run8Rows.map Grid.ofRows
private theorem box36647_1_gram27_run8_eq : (box36647_1_gram27_run0.bind (run row36647Orientation.signs 8 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a8)) = box36647_1_gram27_run8 := by decide +kernel

private def box36647_1_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram27_run8.bind (run row36647Orientation.signs 8 0x3210654286a185613120321042658194986491649254))).map Grid.toRows)
private def box36647_1_gram27_run16 : Option (Grid 11) := box36647_1_gram27_run16Rows.map Grid.ofRows
private theorem box36647_1_gram27_run16_eq : (box36647_1_gram27_run8.bind (run row36647Orientation.signs 8 0x3210654286a185613120321042658194986491649254)) = box36647_1_gram27_run16 := by decide +kernel

private def box36647_1_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram27_run16.bind (run row36647Orientation.signs 3 0x3210654286a1))).map Grid.toRows)
private def box36647_1_gram27_run24 : Option (Grid 11) := box36647_1_gram27_run24Rows.map Grid.ofRows
private theorem box36647_1_gram27_run24_eq : (box36647_1_gram27_run16.bind (run row36647Orientation.signs 3 0x3210654286a1)) = box36647_1_gram27_run24 := by decide +kernel

private theorem box36647_1_gram27_run : box36647_1_gram19_right.bind (run row36647Orientation.signs 27 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a842a621a6a46581946194986491646154) = box36647_1_gram27_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a842a621a6a46581946194986491646154 box36647_1_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a8 box36647_1_gram27_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x3210654286a185613120321042658194986491649254 box36647_1_gram27_run16_eq (box36647_1_gram27_run24_eq)))

private def box36647_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram27_run24 0 0 5 6 (61136576653818) false).map Grid.toRows)
private def box36647_1_gram27_left : Option (Grid 11) := box36647_1_gram27_leftRows.map Grid.ofRows
private theorem box36647_1_gram27_left_eq : splitChild? row36647Orientation.signs box36647_1_gram27_run24 0 0 5 6 (61136576653818) false = box36647_1_gram27_left := by decide +kernel

private def box36647_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram27_run24 0 0 5 6 (61136576653818) true).map Grid.toRows)
private def box36647_1_gram27_right : Option (Grid 11) := box36647_1_gram27_rightRows.map Grid.ofRows
private theorem box36647_1_gram27_right_eq : splitChild? row36647Orientation.signs box36647_1_gram27_run24 0 0 5 6 (61136576653818) true = box36647_1_gram27_right := by decide +kernel

private def box36647_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram27_left.bind (run row36647Orientation.signs 8 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5a465a265426521658194916461528561))).map Grid.toRows)
private def box36647_1_gram28_run0 : Option (Grid 11) := box36647_1_gram28_run0Rows.map Grid.ofRows
private theorem box36647_1_gram28_run0_eq : (box36647_1_gram27_left.bind (run row36647Orientation.signs 8 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5a465a265426521658194916461528561)) = box36647_1_gram28_run0 := by decide +kernel

private def box36647_1_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram28_run0.bind (run row36647Orientation.signs 8 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5))).map Grid.toRows)
private def box36647_1_gram28_run8 : Option (Grid 11) := box36647_1_gram28_run8Rows.map Grid.ofRows
private theorem box36647_1_gram28_run8_eq : (box36647_1_gram28_run0.bind (run row36647Orientation.signs 8 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5)) = box36647_1_gram28_run8 := by decide +kernel

private def box36647_1_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram28_run8.bind (run row36647Orientation.signs 8 0x20979286725470838273749280928742904182a97496928682a5a964986476547254))).map Grid.toRows)
private def box36647_1_gram28_run16 : Option (Grid 11) := box36647_1_gram28_run16Rows.map Grid.ofRows
private theorem box36647_1_gram28_run16_eq : (box36647_1_gram28_run8.bind (run row36647Orientation.signs 8 0x20979286725470838273749280928742904182a97496928682a5a964986476547254)) = box36647_1_gram28_run16 := by decide +kernel

private def box36647_1_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram28_run16.bind (run row36647Orientation.signs 8 0x209792867254708382737492809287429041))).map Grid.toRows)
private def box36647_1_gram28_run24 : Option (Grid 11) := box36647_1_gram28_run24Rows.map Grid.ofRows
private theorem box36647_1_gram28_run24_eq : (box36647_1_gram28_run16.bind (run row36647Orientation.signs 8 0x209792867254708382737492809287429041)) = box36647_1_gram28_run24 := by decide +kernel

private def box36647_1_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram28_run24.bind (run row36647Orientation.signs 1 0x2097))).map Grid.toRows)
private def box36647_1_gram28_run32 : Option (Grid 11) := box36647_1_gram28_run32Rows.map Grid.ofRows
private theorem box36647_1_gram28_run32_eq : (box36647_1_gram28_run24.bind (run row36647Orientation.signs 1 0x2097)) = box36647_1_gram28_run32 := by decide +kernel

private theorem box36647_1_gram28_run : box36647_1_gram27_left.bind (run row36647Orientation.signs 33 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5a465a265426521658194916461528561) = box36647_1_gram28_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5a465a265426521658194916461528561 box36647_1_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5 box36647_1_gram28_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x20979286725470838273749280928742904182a97496928682a5a964986476547254 box36647_1_gram28_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x209792867254708382737492809287429041 box36647_1_gram28_run24_eq (box36647_1_gram28_run32_eq))))

def box36647_1_gram28 : Tree 11 := .close 33 0x20979286725470838273749280928742904182a97496928682a5a9649864765472547692749286a1856140515021928682a5a465a265426521658194916461528561
private theorem box36647_1_gram28_checked : box36647_1_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram28_run (by decide +kernel)

private def box36647_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram27_right.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a16586948194986491646154546264526152))).map Grid.toRows)
private def box36647_1_gram29_run0 : Option (Grid 11) := box36647_1_gram29_run0Rows.map Grid.ofRows
private theorem box36647_1_gram29_run0_eq : (box36647_1_gram27_right.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a16586948194986491646154546264526152)) = box36647_1_gram29_run0 := by decide +kernel

private def box36647_1_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram29_run0.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a165))).map Grid.toRows)
private def box36647_1_gram29_run8 : Option (Grid 11) := box36647_1_gram29_run8Rows.map Grid.ofRows
private theorem box36647_1_gram29_run8_eq : (box36647_1_gram29_run0.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a165)) = box36647_1_gram29_run8 := by decide +kernel

private def box36647_1_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram29_run8.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a154619251))).map Grid.toRows)
private def box36647_1_gram29_run16 : Option (Grid 11) := box36647_1_gram29_run16Rows.map Grid.ofRows
private theorem box36647_1_gram29_run16_eq : (box36647_1_gram29_run8.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a154619251)) = box36647_1_gram29_run16 := by decide +kernel

private def box36647_1_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram29_run16.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273))).map Grid.toRows)
private def box36647_1_gram29_run24 : Option (Grid 11) := box36647_1_gram29_run24Rows.map Grid.ofRows
private theorem box36647_1_gram29_run24_eq : (box36647_1_gram29_run16.bind (run row36647Orientation.signs 8 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273)) = box36647_1_gram29_run24 := by decide +kernel

private def box36647_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram29_run24.bind (run row36647Orientation.signs 7 0x321031a9a398329882a6a265a165))).map Grid.toRows)
private def box36647_1_gram29_run32 : Option (Grid 11) := box36647_1_gram29_run32Rows.map Grid.ofRows
private theorem box36647_1_gram29_run32_eq : (box36647_1_gram29_run24.bind (run row36647Orientation.signs 7 0x321031a9a398329882a6a265a165)) = box36647_1_gram29_run32 := by decide +kernel

private theorem box36647_1_gram29_run : box36647_1_gram27_right.bind (run row36647Orientation.signs 39 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a16586948194986491646154546264526152) = box36647_1_gram29_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a16586948194986491646154546264526152 box36647_1_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a165 box36647_1_gram29_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a154619251 box36647_1_gram29_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273 box36647_1_gram29_run24_eq (box36647_1_gram29_run32_eq))))

def box36647_1_gram29 : Tree 11 := .close 39 0x321031a9a398329882a6a265a1658694a984a384a9649864926461548273879243929372a452645286a15461925142519541654121a682a5a2654265a16586948194986491646154546264526152
private theorem box36647_1_gram29_checked : box36647_1_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram29_run (by decide +kernel)

def box36647_1_gram27 : Tree 11 := .split 27 0x3210654286a1856131203210426581949864916492546152654286a1312032103120321043a842a621a6a46581946194986491646154 5 6 (61136576653818) box36647_1_gram28 box36647_1_gram29
private theorem box36647_1_gram27_checked : box36647_1_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram27_run box36647_1_gram27_left_eq box36647_1_gram27_right_eq box36647_1_gram28_checked box36647_1_gram29_checked

def box36647_1_gram19 : Tree 11 := .split 8 0xa45242a69154a45242a69564a4524251 4 6 (-169159435637610) box36647_1_gram20 box36647_1_gram27
private theorem box36647_1_gram19_checked : box36647_1_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram19_run box36647_1_gram19_left_eq box36647_1_gram19_right_eq box36647_1_gram20_checked box36647_1_gram27_checked

def box36647_1_gram11 : Tree 11 := .split 1 0x6152 4 5 (13651265089218) box36647_1_gram12 box36647_1_gram19
private theorem box36647_1_gram11_checked : box36647_1_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram11_run box36647_1_gram11_left_eq box36647_1_gram11_right_eq box36647_1_gram12_checked box36647_1_gram19_checked

def box36647_1_gram5 : Tree 11 := .split 7 0x21a66194915442a6a49686949564 5 6 (39569293513950) box36647_1_gram6 box36647_1_gram11
private theorem box36647_1_gram5_checked : box36647_1_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram5_run box36647_1_gram5_left_eq box36647_1_gram5_right_eq box36647_1_gram6_checked box36647_1_gram11_checked

private def box36647_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram4_right.bind (run row36647Orientation.signs 7 0x21a661949154a45242a698649564))).map Grid.toRows)
private def box36647_1_gram30_run0 : Option (Grid 11) := box36647_1_gram30_run0Rows.map Grid.ofRows
private theorem box36647_1_gram30_run0_eq : (box36647_1_gram4_right.bind (run row36647Orientation.signs 7 0x21a661949154a45242a698649564)) = box36647_1_gram30_run0 := by decide +kernel

private theorem box36647_1_gram30_run : box36647_1_gram4_right.bind (run row36647Orientation.signs 7 0x21a661949154a45242a698649564) = box36647_1_gram30_run0 :=
  box36647_1_gram30_run0_eq

private def box36647_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram30_run0 0 0 5 6 (46235940812224) false).map Grid.toRows)
private def box36647_1_gram30_left : Option (Grid 11) := box36647_1_gram30_leftRows.map Grid.ofRows
private theorem box36647_1_gram30_left_eq : splitChild? row36647Orientation.signs box36647_1_gram30_run0 0 0 5 6 (46235940812224) false = box36647_1_gram30_left := by decide +kernel

private def box36647_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram30_run0 0 0 5 6 (46235940812224) true).map Grid.toRows)
private def box36647_1_gram30_right : Option (Grid 11) := box36647_1_gram30_rightRows.map Grid.ofRows
private theorem box36647_1_gram30_right_eq : splitChild? row36647Orientation.signs box36647_1_gram30_run0 0 0 5 6 (46235940812224) true = box36647_1_gram30_right := by decide +kernel

private def box36647_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram30_left.bind (run row36647Orientation.signs 8 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6a265a165819461949164915461a59564))).map Grid.toRows)
private def box36647_1_gram31_run0 : Option (Grid 11) := box36647_1_gram31_run0Rows.map Grid.ofRows
private theorem box36647_1_gram31_run0_eq : (box36647_1_gram30_left.bind (run row36647Orientation.signs 8 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6a265a165819461949164915461a59564)) = box36647_1_gram31_run0 := by decide +kernel

private def box36647_1_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram31_run0.bind (run row36647Orientation.signs 8 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6))).map Grid.toRows)
private def box36647_1_gram31_run8 : Option (Grid 11) := box36647_1_gram31_run8Rows.map Grid.ofRows
private theorem box36647_1_gram31_run8_eq : (box36647_1_gram31_run0.bind (run row36647Orientation.signs 8 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6)) = box36647_1_gram31_run8 := by decide +kernel

private def box36647_1_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram31_run8.bind (run row36647Orientation.signs 8 0x9072906260519270509792867083827387928092709290413210928682a5986486a1))).map Grid.toRows)
private def box36647_1_gram31_run16 : Option (Grid 11) := box36647_1_gram31_run16Rows.map Grid.ofRows
private theorem box36647_1_gram31_run16_eq : (box36647_1_gram31_run8.bind (run row36647Orientation.signs 8 0x9072906260519270509792867083827387928092709290413210928682a5986486a1)) = box36647_1_gram31_run16 := by decide +kernel

private def box36647_1_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram31_run16.bind (run row36647Orientation.signs 8 0x907290626051927050979286708382738792))).map Grid.toRows)
private def box36647_1_gram31_run24 : Option (Grid 11) := box36647_1_gram31_run24Rows.map Grid.ofRows
private theorem box36647_1_gram31_run24_eq : (box36647_1_gram31_run16.bind (run row36647Orientation.signs 8 0x907290626051927050979286708382738792)) = box36647_1_gram31_run24 := by decide +kernel

private def box36647_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram31_run24.bind (run row36647Orientation.signs 1 0x9072))).map Grid.toRows)
private def box36647_1_gram31_run32 : Option (Grid 11) := box36647_1_gram31_run32Rows.map Grid.ofRows
private theorem box36647_1_gram31_run32_eq : (box36647_1_gram31_run24.bind (run row36647Orientation.signs 1 0x9072)) = box36647_1_gram31_run32 := by decide +kernel

private theorem box36647_1_gram31_run : box36647_1_gram30_left.bind (run row36647Orientation.signs 33 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6a265a165819461949164915461a59564) = box36647_1_gram31_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6a265a165819461949164915461a59564 box36647_1_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6 box36647_1_gram31_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x9072906260519270509792867083827387928092709290413210928682a5986486a1 box36647_1_gram31_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x907290626051927050979286708382738792 box36647_1_gram31_run24_eq (box36647_1_gram31_run32_eq))))

def box36647_1_gram31 : Tree 11 := .close 33 0x9072906260519270509792867083827387928092709290413210928682a5986486a18561405150213120816486a165a121a6a265a165819461949164915461a59564
private theorem box36647_1_gram31_checked : box36647_1_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram31_run (by decide +kernel)

private def box36647_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram30_right.bind (run row36647Orientation.signs 4 0x86a4a461a2656152))).map Grid.toRows)
private def box36647_1_gram32_run0 : Option (Grid 11) := box36647_1_gram32_run0Rows.map Grid.ofRows
private theorem box36647_1_gram32_run0_eq : (box36647_1_gram30_right.bind (run row36647Orientation.signs 4 0x86a4a461a2656152)) = box36647_1_gram32_run0 := by decide +kernel

private theorem box36647_1_gram32_run : box36647_1_gram30_right.bind (run row36647Orientation.signs 4 0x86a4a461a2656152) = box36647_1_gram32_run0 :=
  box36647_1_gram32_run0_eq

private def box36647_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram32_run0 0 0 4 5 (13651265089218) false).map Grid.toRows)
private def box36647_1_gram32_left : Option (Grid 11) := box36647_1_gram32_leftRows.map Grid.ofRows
private theorem box36647_1_gram32_left_eq : splitChild? row36647Orientation.signs box36647_1_gram32_run0 0 0 4 5 (13651265089218) false = box36647_1_gram32_left := by decide +kernel

private def box36647_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram32_run0 0 0 4 5 (13651265089218) true).map Grid.toRows)
private def box36647_1_gram32_right : Option (Grid 11) := box36647_1_gram32_rightRows.map Grid.ofRows
private theorem box36647_1_gram32_right_eq : splitChild? row36647Orientation.signs box36647_1_gram32_run0 0 0 4 5 (13651265089218) true = box36647_1_gram32_right := by decide +kernel

private def box36647_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram32_left.bind (run row36647Orientation.signs 8 0x7654749242104051321092869864925486a1816450213120321021a682a54265819461948564916491547451))).map Grid.toRows)
private def box36647_1_gram33_run0 : Option (Grid 11) := box36647_1_gram33_run0Rows.map Grid.ofRows
private theorem box36647_1_gram33_run0_eq : (box36647_1_gram32_left.bind (run row36647Orientation.signs 8 0x7654749242104051321092869864925486a1816450213120321021a682a54265819461948564916491547451)) = box36647_1_gram33_run0 := by decide +kernel

private def box36647_1_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram33_run0.bind (run row36647Orientation.signs 8 0x7654749242104051321092869864925486a1816450213120321021a6))).map Grid.toRows)
private def box36647_1_gram33_run8 : Option (Grid 11) := box36647_1_gram33_run8Rows.map Grid.ofRows
private theorem box36647_1_gram33_run8_eq : (box36647_1_gram33_run0.bind (run row36647Orientation.signs 8 0x7654749242104051321092869864925486a1816450213120321021a6)) = box36647_1_gram33_run8 := by decide +kernel

private def box36647_1_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram33_run8.bind (run row36647Orientation.signs 6 0x765474924210405132109286))).map Grid.toRows)
private def box36647_1_gram33_run16 : Option (Grid 11) := box36647_1_gram33_run16Rows.map Grid.ofRows
private theorem box36647_1_gram33_run16_eq : (box36647_1_gram33_run8.bind (run row36647Orientation.signs 6 0x765474924210405132109286)) = box36647_1_gram33_run16 := by decide +kernel

private theorem box36647_1_gram33_run : box36647_1_gram32_left.bind (run row36647Orientation.signs 22 0x7654749242104051321092869864925486a1816450213120321021a682a54265819461948564916491547451) = box36647_1_gram33_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7654749242104051321092869864925486a1816450213120321021a682a54265819461948564916491547451 box36647_1_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7654749242104051321092869864925486a1816450213120321021a6 box36647_1_gram33_run8_eq (box36647_1_gram33_run16_eq))

private def box36647_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram33_run16 0 0 4 6 (-117323378788146) false).map Grid.toRows)
private def box36647_1_gram33_left : Option (Grid 11) := box36647_1_gram33_leftRows.map Grid.ofRows
private theorem box36647_1_gram33_left_eq : splitChild? row36647Orientation.signs box36647_1_gram33_run16 0 0 4 6 (-117323378788146) false = box36647_1_gram33_left := by decide +kernel

private def box36647_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram33_run16 0 0 4 6 (-117323378788146) true).map Grid.toRows)
private def box36647_1_gram33_right : Option (Grid 11) := box36647_1_gram33_rightRows.map Grid.ofRows
private theorem box36647_1_gram33_right_eq : splitChild? row36647Orientation.signs box36647_1_gram33_run16 0 0 4 6 (-117323378788146) true = box36647_1_gram33_right := by decide +kernel

private def box36647_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram33_left.bind (run row36647Orientation.signs 8 0x8073879280927092904192869864827386a187966194986491648164))).map Grid.toRows)
private def box36647_1_gram34_run0 : Option (Grid 11) := box36647_1_gram34_run0Rows.map Grid.ofRows
private theorem box36647_1_gram34_run0_eq : (box36647_1_gram33_left.bind (run row36647Orientation.signs 8 0x8073879280927092904192869864827386a187966194986491648164)) = box36647_1_gram34_run0 := by decide +kernel

private def box36647_1_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram34_run0.bind (run row36647Orientation.signs 6 0x807387928092709290419286))).map Grid.toRows)
private def box36647_1_gram34_run8 : Option (Grid 11) := box36647_1_gram34_run8Rows.map Grid.ofRows
private theorem box36647_1_gram34_run8_eq : (box36647_1_gram34_run0.bind (run row36647Orientation.signs 6 0x807387928092709290419286)) = box36647_1_gram34_run8 := by decide +kernel

private theorem box36647_1_gram34_run : box36647_1_gram33_left.bind (run row36647Orientation.signs 14 0x8073879280927092904192869864827386a187966194986491648164) = box36647_1_gram34_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x8073879280927092904192869864827386a187966194986491648164 box36647_1_gram34_run0_eq (box36647_1_gram34_run8_eq)

def box36647_1_gram34 : Tree 11 := .close 14 0x8073879280927092904192869864827386a187966194986491648164
private theorem box36647_1_gram34_checked : box36647_1_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram34_run (by decide +kernel)

private def box36647_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram33_right.bind (run row36647Orientation.signs 8 0x807387927092806286a190416041928682a5406561949864856491648164605250616041))).map Grid.toRows)
private def box36647_1_gram35_run0 : Option (Grid 11) := box36647_1_gram35_run0Rows.map Grid.ofRows
private theorem box36647_1_gram35_run0_eq : (box36647_1_gram33_right.bind (run row36647Orientation.signs 8 0x807387927092806286a190416041928682a5406561949864856491648164605250616041)) = box36647_1_gram35_run0 := by decide +kernel

private def box36647_1_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram35_run0.bind (run row36647Orientation.signs 8 0x807387927092806286a190416041928682a54065))).map Grid.toRows)
private def box36647_1_gram35_run8 : Option (Grid 11) := box36647_1_gram35_run8Rows.map Grid.ofRows
private theorem box36647_1_gram35_run8_eq : (box36647_1_gram35_run0.bind (run row36647Orientation.signs 8 0x807387927092806286a190416041928682a54065)) = box36647_1_gram35_run8 := by decide +kernel

private def box36647_1_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram35_run8.bind (run row36647Orientation.signs 2 0x80738792))).map Grid.toRows)
private def box36647_1_gram35_run16 : Option (Grid 11) := box36647_1_gram35_run16Rows.map Grid.ofRows
private theorem box36647_1_gram35_run16_eq : (box36647_1_gram35_run8.bind (run row36647Orientation.signs 2 0x80738792)) = box36647_1_gram35_run16 := by decide +kernel

private theorem box36647_1_gram35_run : box36647_1_gram33_right.bind (run row36647Orientation.signs 18 0x807387927092806286a190416041928682a5406561949864856491648164605250616041) = box36647_1_gram35_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x807387927092806286a190416041928682a5406561949864856491648164605250616041 box36647_1_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x807387927092806286a190416041928682a54065 box36647_1_gram35_run8_eq (box36647_1_gram35_run16_eq))

def box36647_1_gram35 : Tree 11 := .close 18 0x807387927092806286a190416041928682a5406561949864856491648164605250616041
private theorem box36647_1_gram35_checked : box36647_1_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram35_run (by decide +kernel)

def box36647_1_gram33 : Tree 11 := .split 22 0x7654749242104051321092869864925486a1816450213120321021a682a54265819461948564916491547451 4 6 (-117323378788146) box36647_1_gram34 box36647_1_gram35
private theorem box36647_1_gram33_checked : box36647_1_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram33_run box36647_1_gram33_left_eq box36647_1_gram33_right_eq box36647_1_gram34_checked box36647_1_gram35_checked

private def box36647_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram32_right.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_1_gram36_run0 : Option (Grid 11) := box36647_1_gram36_run0Rows.map Grid.ofRows
private theorem box36647_1_gram36_run0_eq : (box36647_1_gram32_right.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_1_gram36_run0 := by decide +kernel

private theorem box36647_1_gram36_run : box36647_1_gram32_right.bind (run row36647Orientation.signs 2 0x54624251) = box36647_1_gram36_run0 :=
  box36647_1_gram36_run0_eq

def box36647_1_gram36 : Tree 11 := .close 2 0x54624251
private theorem box36647_1_gram36_checked : box36647_1_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram36_run (by decide +kernel)

def box36647_1_gram32 : Tree 11 := .split 4 0x86a4a461a2656152 4 5 (13651265089218) box36647_1_gram33 box36647_1_gram36
private theorem box36647_1_gram32_checked : box36647_1_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram32_run box36647_1_gram32_left_eq box36647_1_gram32_right_eq box36647_1_gram33_checked box36647_1_gram36_checked

def box36647_1_gram30 : Tree 11 := .split 7 0x21a661949154a45242a698649564 5 6 (46235940812224) box36647_1_gram31 box36647_1_gram32
private theorem box36647_1_gram30_checked : box36647_1_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram30_run box36647_1_gram30_left_eq box36647_1_gram30_right_eq box36647_1_gram31_checked box36647_1_gram32_checked

def box36647_1_gram4 : Tree 11 := .split 1 0x4251 4 6 (-143241407212878) box36647_1_gram5 box36647_1_gram30
theorem box36647_1_gram4_checked : box36647_1_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram4_run box36647_1_gram4_left_eq box36647_1_gram4_right_eq box36647_1_gram5_checked box36647_1_gram30_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
