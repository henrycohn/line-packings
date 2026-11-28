module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
private def box36647_4_gram5_run0 : Option (Grid 11) := box36647_4_gram5_run0Rows.map Grid.ofRows
private theorem box36647_4_gram5_run0_eq : (box36647_4_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_4_gram5_run0 := by decide +kernel

private theorem box36647_4_gram5_run : box36647_4_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_4_gram5_run0 :=
  box36647_4_gram5_run0_eq

private def box36647_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram5_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram5_left : Option (Grid 11) := box36647_4_gram5_leftRows.map Grid.ofRows
private theorem box36647_4_gram5_left_eq : splitChild? row36647Orientation.signs box36647_4_gram5_run0 0 0 5 6 (42575925275774) false = box36647_4_gram5_left := by decide +kernel

private def box36647_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram5_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram5_right : Option (Grid 11) := box36647_4_gram5_rightRows.map Grid.ofRows
private theorem box36647_4_gram5_right_eq : splitChild? row36647Orientation.signs box36647_4_gram5_run0 0 0 5 6 (42575925275774) true = box36647_4_gram5_right := by decide +kernel

private def box36647_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram5_left.bind (run row36647Orientation.signs 8 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a26521656194915465a2a45261a5a26542659564))).map Grid.toRows)
private def box36647_4_gram6_run0 : Option (Grid 11) := box36647_4_gram6_run0Rows.map Grid.ofRows
private theorem box36647_4_gram6_run0_eq : (box36647_4_gram5_left.bind (run row36647Orientation.signs 8 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a26521656194915465a2a45261a5a26542659564)) = box36647_4_gram6_run0 := by decide +kernel

private def box36647_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram6_run0.bind (run row36647Orientation.signs 8 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a2652165))).map Grid.toRows)
private def box36647_4_gram6_run8 : Option (Grid 11) := box36647_4_gram6_run8Rows.map Grid.ofRows
private theorem box36647_4_gram6_run8_eq : (box36647_4_gram6_run0.bind (run row36647Orientation.signs 8 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a2652165)) = box36647_4_gram6_run8 := by decide +kernel

private def box36647_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram6_run8.bind (run row36647Orientation.signs 8 0x65a23210a26565a2a26565a23120321043a8a465a26565a2))).map Grid.toRows)
private def box36647_4_gram6_run16 : Option (Grid 11) := box36647_4_gram6_run16Rows.map Grid.ofRows
private theorem box36647_4_gram6_run16_eq : (box36647_4_gram6_run8.bind (run row36647Orientation.signs 8 0x65a23210a26565a2a26565a23120321043a8a465a26565a2)) = box36647_4_gram6_run16 := by decide +kernel

private def box36647_4_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram6_run16.bind (run row36647Orientation.signs 4 0x65a23210a26565a2))).map Grid.toRows)
private def box36647_4_gram6_run24 : Option (Grid 11) := box36647_4_gram6_run24Rows.map Grid.ofRows
private theorem box36647_4_gram6_run24_eq : (box36647_4_gram6_run16.bind (run row36647Orientation.signs 4 0x65a23210a26565a2)) = box36647_4_gram6_run24 := by decide +kernel

private theorem box36647_4_gram6_run : box36647_4_gram5_left.bind (run row36647Orientation.signs 28 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a26521656194915465a2a45261a5a26542659564) = box36647_4_gram6_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a26521656194915465a2a45261a5a26542659564 box36647_4_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a2652165 box36647_4_gram6_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x65a23210a26565a2a26565a23120321043a8a465a26565a2 box36647_4_gram6_run16_eq (box36647_4_gram6_run24_eq)))

private def box36647_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram6_run24 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram6_left : Option (Grid 11) := box36647_4_gram6_leftRows.map Grid.ofRows
private theorem box36647_4_gram6_left_eq : splitChild? row36647Orientation.signs box36647_4_gram6_run24 0 0 4 5 (16944069611682) false = box36647_4_gram6_left := by decide +kernel

private def box36647_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram6_run24 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram6_right : Option (Grid 11) := box36647_4_gram6_rightRows.map Grid.ofRows
private theorem box36647_4_gram6_right_eq : splitChild? row36647Orientation.signs box36647_4_gram6_run24 0 0 4 5 (16944069611682) true = box36647_4_gram6_right := by decide +kernel

private def box36647_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram6_left.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a06260525021a4654265a165216561949154))).map Grid.toRows)
private def box36647_4_gram7_run0 : Option (Grid 11) := box36647_4_gram7_run0Rows.map Grid.ofRows
private theorem box36647_4_gram7_run0_eq : (box36647_4_gram6_left.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a06260525021a4654265a165216561949154)) = box36647_4_gram7_run0 := by decide +kernel

private def box36647_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run0.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a062))).map Grid.toRows)
private def box36647_4_gram7_run8 : Option (Grid 11) := box36647_4_gram7_run8Rows.map Grid.ofRows
private theorem box36647_4_gram7_run8_eq : (box36647_4_gram7_run0.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a062)) = box36647_4_gram7_run8 := by decide +kernel

private def box36647_4_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run8.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254))).map Grid.toRows)
private def box36647_4_gram7_run16 : Option (Grid 11) := box36647_4_gram7_run16Rows.map Grid.ofRows
private theorem box36647_4_gram7_run16_eq : (box36647_4_gram7_run8.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254)) = box36647_4_gram7_run16 := by decide +kernel

private def box36647_4_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run16.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a0))).map Grid.toRows)
private def box36647_4_gram7_run24 : Option (Grid 11) := box36647_4_gram7_run24Rows.map Grid.ofRows
private theorem box36647_4_gram7_run24_eq : (box36647_4_gram7_run16.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a0)) = box36647_4_gram7_run24 := by decide +kernel

private def box36647_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run24.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276))).map Grid.toRows)
private def box36647_4_gram7_run32 : Option (Grid 11) := box36647_4_gram7_run32Rows.map Grid.ofRows
private theorem box36647_4_gram7_run32_eq : (box36647_4_gram7_run24.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276)) = box36647_4_gram7_run32 := by decide +kernel

private def box36647_4_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run32.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a384327476547254))).map Grid.toRows)
private def box36647_4_gram7_run40 : Option (Grid 11) := box36647_4_gram7_run40Rows.map Grid.ofRows
private theorem box36647_4_gram7_run40_eq : (box36647_4_gram7_run32.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a384327476547254)) = box36647_4_gram7_run40 := by decide +kernel

private def box36647_4_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run40.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a931))).map Grid.toRows)
private def box36647_4_gram7_run48 : Option (Grid 11) := box36647_4_gram7_run48Rows.map Grid.ofRows
private theorem box36647_4_gram7_run48_eq : (box36647_4_gram7_run40.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a931)) = box36647_4_gram7_run48 := by decide +kernel

private def box36647_4_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run48.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a9313120))).map Grid.toRows)
private def box36647_4_gram7_run56 : Option (Grid 11) := box36647_4_gram7_run56Rows.map Grid.ofRows
private theorem box36647_4_gram7_run56_eq : (box36647_4_gram7_run48.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361312092a63274725476927492a9313120)) = box36647_4_gram7_run56 := by decide +kernel

private def box36647_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run56.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361))).map Grid.toRows)
private def box36647_4_gram7_run64 : Option (Grid 11) := box36647_4_gram7_run64Rows.map Grid.ofRows
private theorem box36647_4_gram7_run64_eq : (box36647_4_gram7_run56.bind (run row36647Orientation.signs 8 0x321032a53165a38453747492637243725361)) = box36647_4_gram7_run64 := by decide +kernel

private def box36647_4_gram7_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram7_run64.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_4_gram7_run72 : Option (Grid 11) := box36647_4_gram7_run72Rows.map Grid.ofRows
private theorem box36647_4_gram7_run72_eq : (box36647_4_gram7_run64.bind (run row36647Orientation.signs 1 0x3210)) = box36647_4_gram7_run72 := by decide +kernel

private theorem box36647_4_gram7_run : box36647_4_gram6_left.bind (run row36647Orientation.signs 73 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a06260525021a4654265a165216561949154) = box36647_4_gram7_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a06260525021a4654265a165216561949154 box36647_4_gram7_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a062 box36647_4_gram7_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254 box36647_4_gram7_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a0 box36647_4_gram7_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276 box36647_4_gram7_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a384327476547254 box36647_4_gram7_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a931 box36647_4_gram7_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x321032a53165a38453747492637243725361312092a63274725476927492a9313120 box36647_4_gram7_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x321032a53165a38453747492637243725361 box36647_4_gram7_run64_eq (box36647_4_gram7_run72_eq)))))))))

def box36647_4_gram7 : Tree 11 := .close 73 0x321032a53165a38453747492637243725361312092a63274725476927492a931312092a6a38432747254749293724372a9313120321043a89276a38432747654725476927492937243723120321043a89276a38432747654725476927492437231a043a8a38472547492437243a8a3847254749243727254749292a6a984a964a06260525021a4654265a165216561949154
private theorem box36647_4_gram7_checked : box36647_4_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram7_run (by decide +kernel)

private def box36647_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram6_right.bind (run row36647Orientation.signs 7 0x9154a06260524051502195644251))).map Grid.toRows)
private def box36647_4_gram8_run0 : Option (Grid 11) := box36647_4_gram8_run0Rows.map Grid.ofRows
private theorem box36647_4_gram8_run0_eq : (box36647_4_gram6_right.bind (run row36647Orientation.signs 7 0x9154a06260524051502195644251)) = box36647_4_gram8_run0 := by decide +kernel

private theorem box36647_4_gram8_run : box36647_4_gram6_right.bind (run row36647Orientation.signs 7 0x9154a06260524051502195644251) = box36647_4_gram8_run0 :=
  box36647_4_gram8_run0_eq

private def box36647_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram8_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram8_left : Option (Grid 11) := box36647_4_gram8_leftRows.map Grid.ofRows
private theorem box36647_4_gram8_left_eq : splitChild? row36647Orientation.signs box36647_4_gram8_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram8_left := by decide +kernel

private def box36647_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram8_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram8_right : Option (Grid 11) := box36647_4_gram8_rightRows.map Grid.ofRows
private theorem box36647_4_gram8_right_eq : splitChild? row36647Orientation.signs box36647_4_gram8_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram8_right := by decide +kernel

private def box36647_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram8_left.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495a4654265a165216586946194a9649564))).map Grid.toRows)
private def box36647_4_gram9_run0 : Option (Grid 11) := box36647_4_gram9_run0Rows.map Grid.ofRows
private theorem box36647_4_gram9_run0_eq : (box36647_4_gram8_left.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495a4654265a165216586946194a9649564)) = box36647_4_gram9_run0 := by decide +kernel

private def box36647_4_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram9_run0.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495))).map Grid.toRows)
private def box36647_4_gram9_run8 : Option (Grid 11) := box36647_4_gram9_run8Rows.map Grid.ofRows
private theorem box36647_4_gram9_run8_eq : (box36647_4_gram9_run0.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495)) = box36647_4_gram9_run8 := by decide +kernel

private def box36647_4_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram9_run8.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964))).map Grid.toRows)
private def box36647_4_gram9_run16 : Option (Grid 11) := box36647_4_gram9_run16Rows.map Grid.ofRows
private theorem box36647_4_gram9_run16_eq : (box36647_4_gram9_run8.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964)) = box36647_4_gram9_run16 := by decide +kernel

private def box36647_4_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram9_run16.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254))).map Grid.toRows)
private def box36647_4_gram9_run24 : Option (Grid 11) := box36647_4_gram9_run24Rows.map Grid.ofRows
private theorem box36647_4_gram9_run24_eq : (box36647_4_gram9_run16.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254)) = box36647_4_gram9_run24 := by decide +kernel

private def box36647_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram9_run24.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a9))).map Grid.toRows)
private def box36647_4_gram9_run32 : Option (Grid 11) := box36647_4_gram9_run32Rows.map Grid.ofRows
private theorem box36647_4_gram9_run32_eq : (box36647_4_gram9_run24.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a9)) = box36647_4_gram9_run32 := by decide +kernel

private def box36647_4_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram9_run32.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654))).map Grid.toRows)
private def box36647_4_gram9_run40 : Option (Grid 11) := box36647_4_gram9_run40Rows.map Grid.ofRows
private theorem box36647_4_gram9_run40_eq : (box36647_4_gram9_run32.bind (run row36647Orientation.signs 8 0x5097957470838073749290728072874270a1a75182a69276a76576948654)) = box36647_4_gram9_run40 := by decide +kernel

private def box36647_4_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram9_run40.bind (run row36647Orientation.signs 7 0x5097957470838073749290728072))).map Grid.toRows)
private def box36647_4_gram9_run48 : Option (Grid 11) := box36647_4_gram9_run48Rows.map Grid.ofRows
private theorem box36647_4_gram9_run48_eq : (box36647_4_gram9_run40.bind (run row36647Orientation.signs 7 0x5097957470838073749290728072)) = box36647_4_gram9_run48 := by decide +kernel

private theorem box36647_4_gram9_run : box36647_4_gram8_left.bind (run row36647Orientation.signs 55 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495a4654265a165216586946194a9649564) = box36647_4_gram9_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495a4654265a165216586946194a9649564 box36647_4_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495 box36647_4_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964 box36647_4_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254 box36647_4_gram9_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a9 box36647_4_gram9_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x5097957470838073749290728072874270a1a75182a69276a76576948654 box36647_4_gram9_run40_eq (box36647_4_gram9_run48_eq))))))

def box36647_4_gram9 : Tree 11 := .close 55 0x5097957470838073749290728072874270a1a75182a69276a76576948654765472547154708382737492874280a985a682a6927676949864865476547254749290a1904185a692a686a4a984a964725491547492a0626052502192a67495a4654265a165216586946194a9649564
private theorem box36647_4_gram9_checked : box36647_4_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram9_run (by decide +kernel)

private def box36647_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram8_right.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265a165216581946194a964986495649164))).map Grid.toRows)
private def box36647_4_gram10_run0 : Option (Grid 11) := box36647_4_gram10_run0Rows.map Grid.ofRows
private theorem box36647_4_gram10_run0_eq : (box36647_4_gram8_right.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265a165216581946194a964986495649164)) = box36647_4_gram10_run0 := by decide +kernel

private def box36647_4_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram10_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265))).map Grid.toRows)
private def box36647_4_gram10_run8 : Option (Grid 11) := box36647_4_gram10_run8Rows.map Grid.ofRows
private theorem box36647_4_gram10_run8_eq : (box36647_4_gram10_run0.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265)) = box36647_4_gram10_run8 := by decide +kernel

private def box36647_4_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram10_run8.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a0626052))).map Grid.toRows)
private def box36647_4_gram10_run16 : Option (Grid 11) := box36647_4_gram10_run16Rows.map Grid.ofRows
private theorem box36647_4_gram10_run16_eq : (box36647_4_gram10_run8.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a0626052)) = box36647_4_gram10_run16 := by decide +kernel

private def box36647_4_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram10_run16.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864))).map Grid.toRows)
private def box36647_4_gram10_run24 : Option (Grid 11) := box36647_4_gram10_run24Rows.map Grid.ofRows
private theorem box36647_4_gram10_run24_eq : (box36647_4_gram10_run16.bind (run row36647Orientation.signs 8 0x7210715470837492874270a182a980a982a67496a7659864)) = box36647_4_gram10_run24 := by decide +kernel

private def box36647_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram10_run24.bind (run row36647Orientation.signs 4 0x7210715470837492))).map Grid.toRows)
private def box36647_4_gram10_run32 : Option (Grid 11) := box36647_4_gram10_run32Rows.map Grid.ofRows
private theorem box36647_4_gram10_run32_eq : (box36647_4_gram10_run24.bind (run row36647Orientation.signs 4 0x7210715470837492)) = box36647_4_gram10_run32 := by decide +kernel

private theorem box36647_4_gram10_run : box36647_4_gram8_right.bind (run row36647Orientation.signs 36 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265a165216581946194a964986495649164) = box36647_4_gram10_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265a165216581946194a964986495649164 box36647_4_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265 box36647_4_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a0626052 box36647_4_gram10_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x7210715470837492874270a182a980a982a67496a7659864 box36647_4_gram10_run24_eq (box36647_4_gram10_run32_eq))))

def box36647_4_gram10 : Tree 11 := .close 36 0x7210715470837492874270a182a980a982a67496a7659864765492547254715476927492a062605286a190a1925160519041a02150214265a165216581946194a964986495649164
private theorem box36647_4_gram10_checked : box36647_4_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram10_run (by decide +kernel)

def box36647_4_gram8 : Tree 11 := .split 7 0x9154a06260524051502195644251 4 6 (-170735203596236) box36647_4_gram9 box36647_4_gram10
private theorem box36647_4_gram8_checked : box36647_4_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram8_run box36647_4_gram8_left_eq box36647_4_gram8_right_eq box36647_4_gram9_checked box36647_4_gram10_checked

def box36647_4_gram6 : Tree 11 := .split 28 0x65a23210a26565a2a26565a23120321043a8a465a26565a2a452a265426565a2312042a6a26521656194915465a2a45261a5a26542659564 4 5 (16944069611682) box36647_4_gram7 box36647_4_gram8
private theorem box36647_4_gram6_checked : box36647_4_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram6_run box36647_4_gram6_left_eq box36647_4_gram6_right_eq box36647_4_gram7_checked box36647_4_gram8_checked

private def box36647_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram5_right.bind (run row36647Orientation.signs 2 0x21a66152))).map Grid.toRows)
private def box36647_4_gram11_run0 : Option (Grid 11) := box36647_4_gram11_run0Rows.map Grid.ofRows
private theorem box36647_4_gram11_run0_eq : (box36647_4_gram5_right.bind (run row36647Orientation.signs 2 0x21a66152)) = box36647_4_gram11_run0 := by decide +kernel

private theorem box36647_4_gram11_run : box36647_4_gram5_right.bind (run row36647Orientation.signs 2 0x21a66152) = box36647_4_gram11_run0 :=
  box36647_4_gram11_run0_eq

private def box36647_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram11_run0 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram11_left : Option (Grid 11) := box36647_4_gram11_leftRows.map Grid.ofRows
private theorem box36647_4_gram11_left_eq : splitChild? row36647Orientation.signs box36647_4_gram11_run0 0 0 5 6 (68207780939866) false = box36647_4_gram11_left := by decide +kernel

private def box36647_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram11_run0 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram11_right : Option (Grid 11) := box36647_4_gram11_rightRows.map Grid.ofRows
private theorem box36647_4_gram11_right_eq : splitChild? row36647Orientation.signs box36647_4_gram11_run0 0 0 5 6 (68207780939866) true = box36647_4_gram11_right := by decide +kernel

private def box36647_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram11_left.bind (run row36647Orientation.signs 6 0x216561949154a26595646152))).map Grid.toRows)
private def box36647_4_gram12_run0 : Option (Grid 11) := box36647_4_gram12_run0Rows.map Grid.ofRows
private theorem box36647_4_gram12_run0_eq : (box36647_4_gram11_left.bind (run row36647Orientation.signs 6 0x216561949154a26595646152)) = box36647_4_gram12_run0 := by decide +kernel

private theorem box36647_4_gram12_run : box36647_4_gram11_left.bind (run row36647Orientation.signs 6 0x216561949154a26595646152) = box36647_4_gram12_run0 :=
  box36647_4_gram12_run0_eq

private def box36647_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram12_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram12_left : Option (Grid 11) := box36647_4_gram12_leftRows.map Grid.ofRows
private theorem box36647_4_gram12_left_eq : splitChild? row36647Orientation.signs box36647_4_gram12_run0 0 0 4 5 (16944069611682) false = box36647_4_gram12_left := by decide +kernel

private def box36647_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram12_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram12_right : Option (Grid 11) := box36647_4_gram12_rightRows.map Grid.ofRows
private theorem box36647_4_gram12_right_eq : splitChild? row36647Orientation.signs box36647_4_gram12_run0 0 0 4 5 (16944069611682) true = box36647_4_gram12_right := by decide +kernel

private def box36647_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram12_left.bind (run row36647Orientation.signs 5 0xa4659154a45231204265))).map Grid.toRows)
private def box36647_4_gram13_run0 : Option (Grid 11) := box36647_4_gram13_run0Rows.map Grid.ofRows
private theorem box36647_4_gram13_run0_eq : (box36647_4_gram12_left.bind (run row36647Orientation.signs 5 0xa4659154a45231204265)) = box36647_4_gram13_run0 := by decide +kernel

private theorem box36647_4_gram13_run : box36647_4_gram12_left.bind (run row36647Orientation.signs 5 0xa4659154a45231204265) = box36647_4_gram13_run0 :=
  box36647_4_gram13_run0_eq

private def box36647_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram13_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram13_left : Option (Grid 11) := box36647_4_gram13_leftRows.map Grid.ofRows
private theorem box36647_4_gram13_left_eq : splitChild? row36647Orientation.signs box36647_4_gram13_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram13_left := by decide +kernel

private def box36647_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram13_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram13_right : Option (Grid 11) := box36647_4_gram13_rightRows.map Grid.ofRows
private theorem box36647_4_gram13_right_eq : splitChild? row36647Orientation.signs box36647_4_gram13_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram13_right := by decide +kernel

private def box36647_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram13_left.bind (run row36647Orientation.signs 8 0x90729062605192705097957472547083879274928092904192a682a68265a984a96498648564865491544051502185a6a4654265216586a4869461949564))).map Grid.toRows)
private def box36647_4_gram14_run0 : Option (Grid 11) := box36647_4_gram14_run0Rows.map Grid.ofRows
private theorem box36647_4_gram14_run0_eq : (box36647_4_gram13_left.bind (run row36647Orientation.signs 8 0x90729062605192705097957472547083879274928092904192a682a68265a984a96498648564865491544051502185a6a4654265216586a4869461949564)) = box36647_4_gram14_run0 := by decide +kernel

private def box36647_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram14_run0.bind (run row36647Orientation.signs 8 0x90729062605192705097957472547083879274928092904192a682a68265a984a964986485648654915440515021))).map Grid.toRows)
private def box36647_4_gram14_run8 : Option (Grid 11) := box36647_4_gram14_run8Rows.map Grid.ofRows
private theorem box36647_4_gram14_run8_eq : (box36647_4_gram14_run0.bind (run row36647Orientation.signs 8 0x90729062605192705097957472547083879274928092904192a682a68265a984a964986485648654915440515021)) = box36647_4_gram14_run8 := by decide +kernel

private def box36647_4_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram14_run8.bind (run row36647Orientation.signs 8 0x90729062605192705097957472547083879274928092904192a682a68265))).map Grid.toRows)
private def box36647_4_gram14_run16 : Option (Grid 11) := box36647_4_gram14_run16Rows.map Grid.ofRows
private theorem box36647_4_gram14_run16_eq : (box36647_4_gram14_run8.bind (run row36647Orientation.signs 8 0x90729062605192705097957472547083879274928092904192a682a68265)) = box36647_4_gram14_run16 := by decide +kernel

private def box36647_4_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram14_run16.bind (run row36647Orientation.signs 7 0x9072906260519270509795747254))).map Grid.toRows)
private def box36647_4_gram14_run24 : Option (Grid 11) := box36647_4_gram14_run24Rows.map Grid.ofRows
private theorem box36647_4_gram14_run24_eq : (box36647_4_gram14_run16.bind (run row36647Orientation.signs 7 0x9072906260519270509795747254)) = box36647_4_gram14_run24 := by decide +kernel

private theorem box36647_4_gram14_run : box36647_4_gram13_left.bind (run row36647Orientation.signs 31 0x90729062605192705097957472547083879274928092904192a682a68265a984a96498648564865491544051502185a6a4654265216586a4869461949564) = box36647_4_gram14_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x90729062605192705097957472547083879274928092904192a682a68265a984a96498648564865491544051502185a6a4654265216586a4869461949564 box36647_4_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x90729062605192705097957472547083879274928092904192a682a68265a984a964986485648654915440515021 box36647_4_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x90729062605192705097957472547083879274928092904192a682a68265 box36647_4_gram14_run16_eq (box36647_4_gram14_run24_eq)))

def box36647_4_gram14 : Tree 11 := .close 31 0x90729062605192705097957472547083879274928092904192a682a68265a984a96498648564865491544051502185a6a4654265216586a4869461949564
private theorem box36647_4_gram14_checked : box36647_4_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram14_run (by decide +kernel)

private def box36647_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram13_right.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a46542652165819461949864956485649164))).map Grid.toRows)
private def box36647_4_gram15_run0 : Option (Grid 11) := box36647_4_gram15_run0Rows.map Grid.ofRows
private theorem box36647_4_gram15_run0_eq : (box36647_4_gram13_right.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a46542652165819461949864956485649164)) = box36647_4_gram15_run0 := by decide +kernel

private def box36647_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram15_run0.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a465))).map Grid.toRows)
private def box36647_4_gram15_run8 : Option (Grid 11) := box36647_4_gram15_run8Rows.map Grid.ofRows
private theorem box36647_4_gram15_run8_eq : (box36647_4_gram15_run0.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a465)) = box36647_4_gram15_run8 := by decide +kernel

private def box36647_4_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram15_run8.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964))).map Grid.toRows)
private def box36647_4_gram15_run16 : Option (Grid 11) := box36647_4_gram15_run16Rows.map Grid.ofRows
private theorem box36647_4_gram15_run16_eq : (box36647_4_gram15_run8.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964)) = box36647_4_gram15_run16 := by decide +kernel

private def box36647_4_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram15_run16.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492))).map Grid.toRows)
private def box36647_4_gram15_run24 : Option (Grid 11) := box36647_4_gram15_run24Rows.map Grid.ofRows
private theorem box36647_4_gram15_run24_eq : (box36647_4_gram15_run16.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492)) = box36647_4_gram15_run24 := by decide +kernel

private def box36647_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram15_run24.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a9928672547083))).map Grid.toRows)
private def box36647_4_gram15_run32 : Option (Grid 11) := box36647_4_gram15_run32Rows.map Grid.ofRows
private theorem box36647_4_gram15_run32_eq : (box36647_4_gram15_run24.bind (run row36647Orientation.signs 8 0x907595745074708380738792749280927092907282a9928672547083)) = box36647_4_gram15_run32 := by decide +kernel

private def box36647_4_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram15_run32.bind (run row36647Orientation.signs 6 0x907595745074708380738792))).map Grid.toRows)
private def box36647_4_gram15_run40 : Option (Grid 11) := box36647_4_gram15_run40Rows.map Grid.ofRows
private theorem box36647_4_gram15_run40_eq : (box36647_4_gram15_run32.bind (run row36647Orientation.signs 6 0x907595745074708380738792)) = box36647_4_gram15_run40 := by decide +kernel

private theorem box36647_4_gram15_run : box36647_4_gram13_right.bind (run row36647Orientation.signs 46 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a46542652165819461949864956485649164) = box36647_4_gram15_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a46542652165819461949864956485649164 box36647_4_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a465 box36647_4_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964 box36647_4_gram15_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492 box36647_4_gram15_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x907595745074708380738792749280927092907282a9928672547083 box36647_4_gram15_run32_eq (box36647_4_gram15_run40_eq)))))

def box36647_4_gram15 : Tree 11 := .close 46 0x907595745074708380738792749280927092907282a992867254708382738742321074967654725476927492809290413120321082a992a6a984a964986486a1405150213120321082a5a46542652165819461949864956485649164
private theorem box36647_4_gram15_checked : box36647_4_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram15_run (by decide +kernel)

def box36647_4_gram13 : Tree 11 := .split 5 0xa4659154a45231204265 4 6 (-170735203596236) box36647_4_gram14 box36647_4_gram15
private theorem box36647_4_gram13_checked : box36647_4_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram13_run box36647_4_gram13_left_eq box36647_4_gram13_right_eq box36647_4_gram14_checked box36647_4_gram15_checked

private def box36647_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram12_right.bind (run row36647Orientation.signs 3 0xa45242654251))).map Grid.toRows)
private def box36647_4_gram16_run0 : Option (Grid 11) := box36647_4_gram16_run0Rows.map Grid.ofRows
private theorem box36647_4_gram16_run0_eq : (box36647_4_gram12_right.bind (run row36647Orientation.signs 3 0xa45242654251)) = box36647_4_gram16_run0 := by decide +kernel

private theorem box36647_4_gram16_run : box36647_4_gram12_right.bind (run row36647Orientation.signs 3 0xa45242654251) = box36647_4_gram16_run0 :=
  box36647_4_gram16_run0_eq

private def box36647_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram16_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram16_left : Option (Grid 11) := box36647_4_gram16_leftRows.map Grid.ofRows
private theorem box36647_4_gram16_left_eq : splitChild? row36647Orientation.signs box36647_4_gram16_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram16_left := by decide +kernel

private def box36647_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram16_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram16_right : Option (Grid 11) := box36647_4_gram16_rightRows.map Grid.ofRows
private theorem box36647_4_gram16_right_eq : splitChild? row36647Orientation.signs box36647_4_gram16_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram16_right := by decide +kernel

private def box36647_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram16_left.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a6216586a46194a96491543120a46586949564))).map Grid.toRows)
private def box36647_4_gram17_run0 : Option (Grid 11) := box36647_4_gram17_run0Rows.map Grid.ofRows
private theorem box36647_4_gram17_run0_eq : (box36647_4_gram16_left.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a6216586a46194a96491543120a46586949564)) = box36647_4_gram17_run0 := by decide +kernel

private def box36647_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram17_run0.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a62165))).map Grid.toRows)
private def box36647_4_gram17_run8 : Option (Grid 11) := box36647_4_gram17_run8Rows.map Grid.ofRows
private theorem box36647_4_gram17_run8_eq : (box36647_4_gram17_run0.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a62165)) = box36647_4_gram17_run8 := by decide +kernel

private def box36647_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram17_run8.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a686543120321085a6))).map Grid.toRows)
private def box36647_4_gram17_run16 : Option (Grid 11) := box36647_4_gram17_run16Rows.map Grid.ofRows
private theorem box36647_4_gram17_run16_eq : (box36647_4_gram17_run8.bind (run row36647Orientation.signs 8 0x85a6321086543120321085a686543120321085a6)) = box36647_4_gram17_run16 := by decide +kernel

private def box36647_4_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram17_run16.bind (run row36647Orientation.signs 2 0x85a63210))).map Grid.toRows)
private def box36647_4_gram17_run24 : Option (Grid 11) := box36647_4_gram17_run24Rows.map Grid.ofRows
private theorem box36647_4_gram17_run24_eq : (box36647_4_gram17_run16.bind (run row36647Orientation.signs 2 0x85a63210)) = box36647_4_gram17_run24 := by decide +kernel

private theorem box36647_4_gram17_run : box36647_4_gram16_left.bind (run row36647Orientation.signs 26 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a6216586a46194a96491543120a46586949564) = box36647_4_gram17_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a6216586a46194a96491543120a46586949564 box36647_4_gram17_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a62165 box36647_4_gram17_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6321086543120321085a686543120321085a6 box36647_4_gram17_run16_eq (box36647_4_gram17_run24_eq)))

private def box36647_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram17_run24 0 0 4 5 (29759997443728) false).map Grid.toRows)
private def box36647_4_gram17_left : Option (Grid 11) := box36647_4_gram17_leftRows.map Grid.ofRows
private theorem box36647_4_gram17_left_eq : splitChild? row36647Orientation.signs box36647_4_gram17_run24 0 0 4 5 (29759997443728) false = box36647_4_gram17_left := by decide +kernel

private def box36647_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram17_run24 0 0 4 5 (29759997443728) true).map Grid.toRows)
private def box36647_4_gram17_right : Option (Grid 11) := box36647_4_gram17_rightRows.map Grid.ofRows
private theorem box36647_4_gram17_right_eq : splitChild? row36647Orientation.signs box36647_4_gram17_run24 0 0 4 5 (29759997443728) true = box36647_4_gram17_right := by decide +kernel

private def box36647_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram17_left.bind (run row36647Orientation.signs 8 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a9648654725474927495a465426592544251))).map Grid.toRows)
private def box36647_4_gram18_run0 : Option (Grid 11) := box36647_4_gram18_run0Rows.map Grid.ofRows
private theorem box36647_4_gram18_run0_eq : (box36647_4_gram17_left.bind (run row36647Orientation.signs 8 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a9648654725474927495a465426592544251)) = box36647_4_gram18_run0 := by decide +kernel

private def box36647_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram18_run0.bind (run row36647Orientation.signs 8 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a964))).map Grid.toRows)
private def box36647_4_gram18_run8 : Option (Grid 11) := box36647_4_gram18_run8Rows.map Grid.ofRows
private theorem box36647_4_gram18_run8_eq : (box36647_4_gram18_run0.bind (run row36647Orientation.signs 8 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a964)) = box36647_4_gram18_run8 := by decide +kernel

private def box36647_4_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram18_run8.bind (run row36647Orientation.signs 8 0x2130329882a692863184986486548273937243728742))).map Grid.toRows)
private def box36647_4_gram18_run16 : Option (Grid 11) := box36647_4_gram18_run16Rows.map Grid.ofRows
private theorem box36647_4_gram18_run16_eq : (box36647_4_gram18_run8.bind (run row36647Orientation.signs 8 0x2130329882a692863184986486548273937243728742)) = box36647_4_gram18_run16 := by decide +kernel

private def box36647_4_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram18_run16.bind (run row36647Orientation.signs 3 0x2130329882a6))).map Grid.toRows)
private def box36647_4_gram18_run24 : Option (Grid 11) := box36647_4_gram18_run24Rows.map Grid.ofRows
private theorem box36647_4_gram18_run24_eq : (box36647_4_gram18_run16.bind (run row36647Orientation.signs 3 0x2130329882a6)) = box36647_4_gram18_run24 := by decide +kernel

private theorem box36647_4_gram18_run : box36647_4_gram17_left.bind (run row36647Orientation.signs 27 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a9648654725474927495a465426592544251) = box36647_4_gram18_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a9648654725474927495a465426592544251 box36647_4_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a964 box36647_4_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x2130329882a692863184986486548273937243728742 box36647_4_gram18_run16_eq (box36647_4_gram18_run24_eq)))

def box36647_4_gram18 : Tree 11 := .close 27 0x2130329882a69286318498648654827393724372874285a682a681a67254749292a6a984a9648654725474927495a465426592544251
private theorem box36647_4_gram18_checked : box36647_4_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram18_run (by decide +kernel)

private def box36647_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram17_right.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a681a67495a46542659564865461544251))).map Grid.toRows)
private def box36647_4_gram19_run0 : Option (Grid 11) := box36647_4_gram19_run0Rows.map Grid.ofRows
private theorem box36647_4_gram19_run0_eq : (box36647_4_gram17_right.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a681a67495a46542659564865461544251)) = box36647_4_gram19_run0 := by decide +kernel

private def box36647_4_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram19_run0.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a6))).map Grid.toRows)
private def box36647_4_gram19_run8 : Option (Grid 11) := box36647_4_gram19_run8Rows.map Grid.ofRows
private theorem box36647_4_gram19_run8_eq : (box36647_4_gram19_run0.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a6)) = box36647_4_gram19_run8 := by decide +kernel

private def box36647_4_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram19_run8.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a6865472547492))).map Grid.toRows)
private def box36647_4_gram19_run16 : Option (Grid 11) := box36647_4_gram19_run16Rows.map Grid.ofRows
private theorem box36647_4_gram19_run16_eq : (box36647_4_gram19_run8.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a6865472547492)) = box36647_4_gram19_run16 := by decide +kernel

private def box36647_4_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram19_run16.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254))).map Grid.toRows)
private def box36647_4_gram19_run24 : Option (Grid 11) := box36647_4_gram19_run24Rows.map Grid.ofRows
private theorem box36647_4_gram19_run24_eq : (box36647_4_gram19_run16.bind (run row36647Orientation.signs 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254)) = box36647_4_gram19_run24 := by decide +kernel

private def box36647_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram19_run24.bind (run row36647Orientation.signs 8 0x72312130312032103284318471548273))).map Grid.toRows)
private def box36647_4_gram19_run32 : Option (Grid 11) := box36647_4_gram19_run32Rows.map Grid.ofRows
private theorem box36647_4_gram19_run32_eq : (box36647_4_gram19_run24.bind (run row36647Orientation.signs 8 0x72312130312032103284318471548273)) = box36647_4_gram19_run32 := by decide +kernel

private theorem box36647_4_gram19_run : box36647_4_gram17_right.bind (run row36647Orientation.signs 40 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a681a67495a46542659564865461544251) = box36647_4_gram19_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a681a67495a46542659564865461544251 box36647_4_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a6 box36647_4_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a6865472547492 box36647_4_gram19_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x7231213031203210328431847154827374924372874243a882a6a38486547254 box36647_4_gram19_run24_eq (box36647_4_gram19_run32_eq))))

def box36647_4_gram19 : Tree 11 := .close 40 0x7231213031203210328431847154827374924372874243a882a6a38486547254827374924372874285a686547254749285a682a68654925472542154749285a681a67495a46542659564865461544251
private theorem box36647_4_gram19_checked : box36647_4_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram19_run (by decide +kernel)

def box36647_4_gram17 : Tree 11 := .split 26 0x85a6321086543120321085a686543120321085a68654312032103120321085a692a6216586a46194a96491543120a46586949564 4 5 (29759997443728) box36647_4_gram18 box36647_4_gram19
private theorem box36647_4_gram17_checked : box36647_4_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram17_run box36647_4_gram17_left_eq box36647_4_gram17_right_eq box36647_4_gram18_checked box36647_4_gram19_checked

private def box36647_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram16_right.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a46542652165819461949864956491646154))).map Grid.toRows)
private def box36647_4_gram20_run0 : Option (Grid 11) := box36647_4_gram20_run0Rows.map Grid.ofRows
private theorem box36647_4_gram20_run0_eq : (box36647_4_gram16_right.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a46542652165819461949864956491646154)) = box36647_4_gram20_run0 := by decide +kernel

private def box36647_4_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram20_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a465))).map Grid.toRows)
private def box36647_4_gram20_run8 : Option (Grid 11) := box36647_4_gram20_run8Rows.map Grid.ofRows
private theorem box36647_4_gram20_run8_eq : (box36647_4_gram20_run0.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a465)) = box36647_4_gram20_run8 := by decide +kernel

private def box36647_4_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram20_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210))).map Grid.toRows)
private def box36647_4_gram20_run16 : Option (Grid 11) := box36647_4_gram20_run16Rows.map Grid.ofRows
private theorem box36647_4_gram20_run16_eq : (box36647_4_gram20_run8.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210)) = box36647_4_gram20_run16 := by decide +kernel

private def box36647_4_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram20_run16.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742))).map Grid.toRows)
private def box36647_4_gram20_run24 : Option (Grid 11) := box36647_4_gram20_run24Rows.map Grid.ofRows
private theorem box36647_4_gram20_run24_eq : (box36647_4_gram20_run16.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742)) = box36647_4_gram20_run24 := by decide +kernel

private def box36647_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram20_run24.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a992867254708382737492))).map Grid.toRows)
private def box36647_4_gram20_run32 : Option (Grid 11) := box36647_4_gram20_run32Rows.map Grid.ofRows
private theorem box36647_4_gram20_run32_eq : (box36647_4_gram20_run24.bind (run row36647Orientation.signs 8 0x80738792809270929072984282a992867254708382737492)) = box36647_4_gram20_run32 := by decide +kernel

private def box36647_4_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram20_run32.bind (run row36647Orientation.signs 4 0x8073879280927092))).map Grid.toRows)
private def box36647_4_gram20_run40 : Option (Grid 11) := box36647_4_gram20_run40Rows.map Grid.ofRows
private theorem box36647_4_gram20_run40_eq : (box36647_4_gram20_run32.bind (run row36647Orientation.signs 4 0x8073879280927092)) = box36647_4_gram20_run40 := by decide +kernel

private theorem box36647_4_gram20_run : box36647_4_gram16_right.bind (run row36647Orientation.signs 44 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a46542652165819461949864956491646154) = box36647_4_gram20_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a46542652165819461949864956491646154 box36647_4_gram20_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a465 box36647_4_gram20_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210 box36647_4_gram20_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742 box36647_4_gram20_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x80738792809270929072984282a992867254708382737492 box36647_4_gram20_run32_eq (box36647_4_gram20_run40_eq)))))

def box36647_4_gram20 : Tree 11 := .close 44 0x80738792809270929072984282a9928672547083827374928092874282a992867254827374928742321082a5725474928561904131203210a9649864925486a1405150213120a46542652165819461949864956491646154
private theorem box36647_4_gram20_checked : box36647_4_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram20_run (by decide +kernel)

def box36647_4_gram16 : Tree 11 := .split 3 0xa45242654251 4 6 (-170735203596236) box36647_4_gram17 box36647_4_gram20
private theorem box36647_4_gram16_checked : box36647_4_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram16_run box36647_4_gram16_left_eq box36647_4_gram16_right_eq box36647_4_gram17_checked box36647_4_gram20_checked

def box36647_4_gram12 : Tree 11 := .split 6 0x216561949154a26595646152 4 5 (16944069611682) box36647_4_gram13 box36647_4_gram16
private theorem box36647_4_gram12_checked : box36647_4_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram12_run box36647_4_gram12_left_eq box36647_4_gram12_right_eq box36647_4_gram13_checked box36647_4_gram16_checked

private def box36647_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram11_right.bind (run row36647Orientation.signs 5 0x426542a6a26521656152))).map Grid.toRows)
private def box36647_4_gram21_run0 : Option (Grid 11) := box36647_4_gram21_run0Rows.map Grid.ofRows
private theorem box36647_4_gram21_run0_eq : (box36647_4_gram11_right.bind (run row36647Orientation.signs 5 0x426542a6a26521656152)) = box36647_4_gram21_run0 := by decide +kernel

private theorem box36647_4_gram21_run : box36647_4_gram11_right.bind (run row36647Orientation.signs 5 0x426542a6a26521656152) = box36647_4_gram21_run0 :=
  box36647_4_gram21_run0_eq

private def box36647_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram21_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram21_left : Option (Grid 11) := box36647_4_gram21_leftRows.map Grid.ofRows
private theorem box36647_4_gram21_left_eq : splitChild? row36647Orientation.signs box36647_4_gram21_run0 0 0 4 5 (16944069611682) false = box36647_4_gram21_left := by decide +kernel

private def box36647_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram21_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram21_right : Option (Grid 11) := box36647_4_gram21_rightRows.map Grid.ofRows
private theorem box36647_4_gram21_right_eq : splitChild? row36647Orientation.signs box36647_4_gram21_run0 0 0 4 5 (16944069611682) true = box36647_4_gram21_right := by decide +kernel

private def box36647_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram21_left.bind (run row36647Orientation.signs 3 0xa4659154a452))).map Grid.toRows)
private def box36647_4_gram22_run0 : Option (Grid 11) := box36647_4_gram22_run0Rows.map Grid.ofRows
private theorem box36647_4_gram22_run0_eq : (box36647_4_gram21_left.bind (run row36647Orientation.signs 3 0xa4659154a452)) = box36647_4_gram22_run0 := by decide +kernel

private theorem box36647_4_gram22_run : box36647_4_gram21_left.bind (run row36647Orientation.signs 3 0xa4659154a452) = box36647_4_gram22_run0 :=
  box36647_4_gram22_run0_eq

private def box36647_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram22_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram22_left : Option (Grid 11) := box36647_4_gram22_leftRows.map Grid.ofRows
private theorem box36647_4_gram22_left_eq : splitChild? row36647Orientation.signs box36647_4_gram22_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram22_left := by decide +kernel

private def box36647_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram22_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram22_right : Option (Grid 11) := box36647_4_gram22_rightRows.map Grid.ofRows
private theorem box36647_4_gram22_right_eq : splitChild? row36647Orientation.signs box36647_4_gram22_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram22_right := by decide +kernel

private def box36647_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram22_left.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021312085a6a4654265216586a486946194))).map Grid.toRows)
private def box36647_4_gram23_run0 : Option (Grid 11) := box36647_4_gram23_run0Rows.map Grid.ofRows
private theorem box36647_4_gram23_run0_eq : (box36647_4_gram22_left.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021312085a6a4654265216586a486946194)) = box36647_4_gram23_run0 := by decide +kernel

private def box36647_4_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram23_run0.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021))).map Grid.toRows)
private def box36647_4_gram23_run8 : Option (Grid 11) := box36647_4_gram23_run8Rows.map Grid.ofRows
private theorem box36647_4_gram23_run8_eq : (box36647_4_gram23_run0.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021)) = box36647_4_gram23_run8 := by decide +kernel

private def box36647_4_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram23_run8.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a6))).map Grid.toRows)
private def box36647_4_gram23_run16 : Option (Grid 11) := box36647_4_gram23_run16Rows.map Grid.ofRows
private theorem box36647_4_gram23_run16_eq : (box36647_4_gram23_run8.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a6)) = box36647_4_gram23_run16 := by decide +kernel

private def box36647_4_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram23_run16.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864))).map Grid.toRows)
private def box36647_4_gram23_run24 : Option (Grid 11) := box36647_4_gram23_run24Rows.map Grid.ofRows
private theorem box36647_4_gram23_run24_eq : (box36647_4_gram23_run16.bind (run row36647Orientation.signs 8 0x874287328230329832979286725482737492938293728041321082a681659864)) = box36647_4_gram23_run24 := by decide +kernel

private def box36647_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram23_run24.bind (run row36647Orientation.signs 8 0x87428732823032983297928672548273))).map Grid.toRows)
private def box36647_4_gram23_run32 : Option (Grid 11) := box36647_4_gram23_run32Rows.map Grid.ofRows
private theorem box36647_4_gram23_run32_eq : (box36647_4_gram23_run24.bind (run row36647Orientation.signs 8 0x87428732823032983297928672548273)) = box36647_4_gram23_run32 := by decide +kernel

private theorem box36647_4_gram23_run : box36647_4_gram22_left.bind (run row36647Orientation.signs 40 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021312085a6a4654265216586a486946194) = box36647_4_gram23_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021312085a6a4654265216586a486946194 box36647_4_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021 box36647_4_gram23_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a6 box36647_4_gram23_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x874287328230329832979286725482737492938293728041321082a681659864 box36647_4_gram23_run24_eq (box36647_4_gram23_run32_eq))))

def box36647_4_gram23 : Tree 11 := .close 40 0x874287328230329832979286725482737492938293728041321082a681659864875486547254879274923120321085a692a682a6a98498648564865440515021312085a6a4654265216586a486946194
private theorem box36647_4_gram23_checked : box36647_4_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram23_run (by decide +kernel)

private def box36647_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram22_right.bind (run row36647Orientation.signs 8 0x986486a18194a984a964986440515021a465216586a461949164))).map Grid.toRows)
private def box36647_4_gram24_run0 : Option (Grid 11) := box36647_4_gram24_run0Rows.map Grid.ofRows
private theorem box36647_4_gram24_run0_eq : (box36647_4_gram22_right.bind (run row36647Orientation.signs 8 0x986486a18194a984a964986440515021a465216586a461949164)) = box36647_4_gram24_run0 := by decide +kernel

private def box36647_4_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram24_run0.bind (run row36647Orientation.signs 5 0x986486a18194a984a964))).map Grid.toRows)
private def box36647_4_gram24_run8 : Option (Grid 11) := box36647_4_gram24_run8Rows.map Grid.ofRows
private theorem box36647_4_gram24_run8_eq : (box36647_4_gram24_run0.bind (run row36647Orientation.signs 5 0x986486a18194a984a964)) = box36647_4_gram24_run8 := by decide +kernel

private theorem box36647_4_gram24_run : box36647_4_gram22_right.bind (run row36647Orientation.signs 13 0x986486a18194a984a964986440515021a465216586a461949164) = box36647_4_gram24_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x986486a18194a984a964986440515021a465216586a461949164 box36647_4_gram24_run0_eq (box36647_4_gram24_run8_eq)

private def box36647_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram24_run8 0 0 5 6 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram24_left : Option (Grid 11) := box36647_4_gram24_leftRows.map Grid.ofRows
private theorem box36647_4_gram24_left_eq : splitChild? row36647Orientation.signs box36647_4_gram24_run8 0 0 5 6 (81023708771912) false = box36647_4_gram24_left := by decide +kernel

private def box36647_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram24_run8 0 0 5 6 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram24_right : Option (Grid 11) := box36647_4_gram24_rightRows.map Grid.ofRows
private theorem box36647_4_gram24_right_eq : splitChild? row36647Orientation.signs box36647_4_gram24_run8 0 0 5 6 (81023708771912) true = box36647_4_gram24_right := by decide +kernel

private def box36647_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram24_left.bind (run row36647Orientation.signs 8 0x521050977083879280929041502182a992a682a5a26521659564856491646152))).map Grid.toRows)
private def box36647_4_gram25_run0 : Option (Grid 11) := box36647_4_gram25_run0Rows.map Grid.ofRows
private theorem box36647_4_gram25_run0_eq : (box36647_4_gram24_left.bind (run row36647Orientation.signs 8 0x521050977083879280929041502182a992a682a5a26521659564856491646152)) = box36647_4_gram25_run0 := by decide +kernel

private def box36647_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram25_run0.bind (run row36647Orientation.signs 8 0x521050977083879280929041502182a9))).map Grid.toRows)
private def box36647_4_gram25_run8 : Option (Grid 11) := box36647_4_gram25_run8Rows.map Grid.ofRows
private theorem box36647_4_gram25_run8_eq : (box36647_4_gram25_run0.bind (run row36647Orientation.signs 8 0x521050977083879280929041502182a9)) = box36647_4_gram25_run8 := by decide +kernel

private theorem box36647_4_gram25_run : box36647_4_gram24_left.bind (run row36647Orientation.signs 16 0x521050977083879280929041502182a992a682a5a26521659564856491646152) = box36647_4_gram25_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x521050977083879280929041502182a992a682a5a26521659564856491646152 box36647_4_gram25_run0_eq (box36647_4_gram25_run8_eq)

def box36647_4_gram25 : Tree 11 := .close 16 0x521050977083879280929041502182a992a682a5a26521659564856491646152
private theorem box36647_4_gram25_checked : box36647_4_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram25_run (by decide +kernel)

private def box36647_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram24_right.bind (run row36647Orientation.signs 8 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a681a621a6a465a2654265a16591646152))).map Grid.toRows)
private def box36647_4_gram26_run0 : Option (Grid 11) := box36647_4_gram26_run0Rows.map Grid.ofRows
private theorem box36647_4_gram26_run0_eq : (box36647_4_gram24_right.bind (run row36647Orientation.signs 8 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a681a621a6a465a2654265a16591646152)) = box36647_4_gram26_run0 := by decide +kernel

private def box36647_4_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram26_run0.bind (run row36647Orientation.signs 8 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a6))).map Grid.toRows)
private def box36647_4_gram26_run8 : Option (Grid 11) := box36647_4_gram26_run8Rows.map Grid.ofRows
private theorem box36647_4_gram26_run8_eq : (box36647_4_gram26_run0.bind (run row36647Orientation.signs 8 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a6)) = box36647_4_gram26_run8 := by decide +kernel

private def box36647_4_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram26_run8.bind (run row36647Orientation.signs 8 0x807387928092709298429041821082a992a680658194))).map Grid.toRows)
private def box36647_4_gram26_run16 : Option (Grid 11) := box36647_4_gram26_run16Rows.map Grid.ofRows
private theorem box36647_4_gram26_run16_eq : (box36647_4_gram26_run8.bind (run row36647Orientation.signs 8 0x807387928092709298429041821082a992a680658194)) = box36647_4_gram26_run16 := by decide +kernel

private def box36647_4_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram26_run16.bind (run row36647Orientation.signs 3 0x807387928092))).map Grid.toRows)
private def box36647_4_gram26_run24 : Option (Grid 11) := box36647_4_gram26_run24Rows.map Grid.ofRows
private theorem box36647_4_gram26_run24_eq : (box36647_4_gram26_run16.bind (run row36647Orientation.signs 3 0x807387928092)) = box36647_4_gram26_run24 := by decide +kernel

private theorem box36647_4_gram26_run : box36647_4_gram24_right.bind (run row36647Orientation.signs 27 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a681a621a6a465a2654265a16591646152) = box36647_4_gram26_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a681a621a6a465a2654265a16591646152 box36647_4_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a6 box36647_4_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x807387928092709298429041821082a992a680658194 box36647_4_gram26_run16_eq (box36647_4_gram26_run24_eq)))

def box36647_4_gram26 : Tree 11 := .close 27 0x807387928092709298429041821082a992a680658194a984a964605286a1502185a682a642a681a621a6a465a2654265a16591646152
private theorem box36647_4_gram26_checked : box36647_4_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram26_run (by decide +kernel)

def box36647_4_gram24 : Tree 11 := .split 13 0x986486a18194a984a964986440515021a465216586a461949164 5 6 (81023708771912) box36647_4_gram25 box36647_4_gram26
private theorem box36647_4_gram24_checked : box36647_4_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram24_run box36647_4_gram24_left_eq box36647_4_gram24_right_eq box36647_4_gram25_checked box36647_4_gram26_checked

def box36647_4_gram22 : Tree 11 := .split 3 0xa4659154a452 4 6 (-170735203596236) box36647_4_gram23 box36647_4_gram24
private theorem box36647_4_gram22_checked : box36647_4_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram22_run box36647_4_gram22_left_eq box36647_4_gram22_right_eq box36647_4_gram23_checked box36647_4_gram24_checked

private def box36647_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram21_right.bind (run row36647Orientation.signs 8 0x31206194915443a8a4659564a4524251))).map Grid.toRows)
private def box36647_4_gram27_run0 : Option (Grid 11) := box36647_4_gram27_run0Rows.map Grid.ofRows
private theorem box36647_4_gram27_run0_eq : (box36647_4_gram21_right.bind (run row36647Orientation.signs 8 0x31206194915443a8a4659564a4524251)) = box36647_4_gram27_run0 := by decide +kernel

private theorem box36647_4_gram27_run : box36647_4_gram21_right.bind (run row36647Orientation.signs 8 0x31206194915443a8a4659564a4524251) = box36647_4_gram27_run0 :=
  box36647_4_gram27_run0_eq

private def box36647_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram27_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram27_left : Option (Grid 11) := box36647_4_gram27_leftRows.map Grid.ofRows
private theorem box36647_4_gram27_left_eq : splitChild? row36647Orientation.signs box36647_4_gram27_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram27_left := by decide +kernel

private def box36647_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram27_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram27_right : Option (Grid 11) := box36647_4_gram27_rightRows.map Grid.ofRows
private theorem box36647_4_gram27_right_eq : splitChild? row36647Orientation.signs box36647_4_gram27_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram27_right := by decide +kernel

private def box36647_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram27_left.bind (run row36647Orientation.signs 8 0x321031203210312086a4a4652165869495646154))).map Grid.toRows)
private def box36647_4_gram28_run0 : Option (Grid 11) := box36647_4_gram28_run0Rows.map Grid.ofRows
private theorem box36647_4_gram28_run0_eq : (box36647_4_gram27_left.bind (run row36647Orientation.signs 8 0x321031203210312086a4a4652165869495646154)) = box36647_4_gram28_run0 := by decide +kernel

private def box36647_4_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram28_run0.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_4_gram28_run8 : Option (Grid 11) := box36647_4_gram28_run8Rows.map Grid.ofRows
private theorem box36647_4_gram28_run8_eq : (box36647_4_gram28_run0.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_4_gram28_run8 := by decide +kernel

private theorem box36647_4_gram28_run : box36647_4_gram27_left.bind (run row36647Orientation.signs 10 0x321031203210312086a4a4652165869495646154) = box36647_4_gram28_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x321031203210312086a4a4652165869495646154 box36647_4_gram28_run0_eq (box36647_4_gram28_run8_eq)

private def box36647_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram28_run8 0 0 5 6 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram28_left : Option (Grid 11) := box36647_4_gram28_leftRows.map Grid.ofRows
private theorem box36647_4_gram28_left_eq : splitChild? row36647Orientation.signs box36647_4_gram28_run8 0 0 5 6 (81023708771912) false = box36647_4_gram28_left := by decide +kernel

private def box36647_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram28_run8 0 0 5 6 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram28_right : Option (Grid 11) := box36647_4_gram28_rightRows.map Grid.ofRows
private theorem box36647_4_gram28_right_eq : splitChild? row36647Orientation.signs box36647_4_gram28_run8 0 0 5 6 (81023708771912) true = box36647_4_gram28_right := by decide +kernel

private def box36647_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram28_left.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a686547254749285a692a6a984a96481a6a465a2654265))).map Grid.toRows)
private def box36647_4_gram29_run0 : Option (Grid 11) := box36647_4_gram29_run0Rows.map Grid.ofRows
private theorem box36647_4_gram29_run0_eq : (box36647_4_gram28_left.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a686547254749285a692a6a984a96481a6a465a2654265)) = box36647_4_gram29_run0 := by decide +kernel

private def box36647_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram29_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a6865472547492))).map Grid.toRows)
private def box36647_4_gram29_run8 : Option (Grid 11) := box36647_4_gram29_run8Rows.map Grid.ofRows
private theorem box36647_4_gram29_run8_eq : (box36647_4_gram29_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a6865472547492)) = box36647_4_gram29_run8 := by decide +kernel

private def box36647_4_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram29_run8.bind (run row36647Orientation.signs 2 0x32103284))).map Grid.toRows)
private def box36647_4_gram29_run16 : Option (Grid 11) := box36647_4_gram29_run16Rows.map Grid.ofRows
private theorem box36647_4_gram29_run16_eq : (box36647_4_gram29_run8.bind (run row36647Orientation.signs 2 0x32103284)) = box36647_4_gram29_run16 := by decide +kernel

private theorem box36647_4_gram29_run : box36647_4_gram28_left.bind (run row36647Orientation.signs 18 0x32103284318482734372874282a686547254749285a692a6a984a96481a6a465a2654265) = box36647_4_gram29_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x32103284318482734372874282a686547254749285a692a6a984a96481a6a465a2654265 box36647_4_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x32103284318482734372874282a6865472547492 box36647_4_gram29_run8_eq (box36647_4_gram29_run16_eq))

def box36647_4_gram29 : Tree 11 := .close 18 0x32103284318482734372874282a686547254749285a692a6a984a96481a6a465a2654265
private theorem box36647_4_gram29_checked : box36647_4_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram29_run (by decide +kernel)

private def box36647_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram28_right.bind (run row36647Orientation.signs 8 0x85a6865485a686546052506185a686546052502185a642a6a265216561546152))).map Grid.toRows)
private def box36647_4_gram30_run0 : Option (Grid 11) := box36647_4_gram30_run0Rows.map Grid.ofRows
private theorem box36647_4_gram30_run0_eq : (box36647_4_gram28_right.bind (run row36647Orientation.signs 8 0x85a6865485a686546052506185a686546052502185a642a6a265216561546152)) = box36647_4_gram30_run0 := by decide +kernel

private def box36647_4_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram30_run0.bind (run row36647Orientation.signs 8 0x85a6865485a686546052506185a68654))).map Grid.toRows)
private def box36647_4_gram30_run8 : Option (Grid 11) := box36647_4_gram30_run8Rows.map Grid.ofRows
private theorem box36647_4_gram30_run8_eq : (box36647_4_gram30_run0.bind (run row36647Orientation.signs 8 0x85a6865485a686546052506185a68654)) = box36647_4_gram30_run8 := by decide +kernel

private theorem box36647_4_gram30_run : box36647_4_gram28_right.bind (run row36647Orientation.signs 16 0x85a6865485a686546052506185a686546052502185a642a6a265216561546152) = box36647_4_gram30_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a6865485a686546052506185a686546052502185a642a6a265216561546152 box36647_4_gram30_run0_eq (box36647_4_gram30_run8_eq)

private def box36647_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram30_run8 0 0 4 5 (29759997443728) false).map Grid.toRows)
private def box36647_4_gram30_left : Option (Grid 11) := box36647_4_gram30_leftRows.map Grid.ofRows
private theorem box36647_4_gram30_left_eq : splitChild? row36647Orientation.signs box36647_4_gram30_run8 0 0 4 5 (29759997443728) false = box36647_4_gram30_left := by decide +kernel

private def box36647_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram30_run8 0 0 4 5 (29759997443728) true).map Grid.toRows)
private def box36647_4_gram30_right : Option (Grid 11) := box36647_4_gram30_rightRows.map Grid.ofRows
private theorem box36647_4_gram30_right_eq : splitChild? row36647Orientation.signs box36647_4_gram30_run8 0 0 4 5 (29759997443728) true = box36647_4_gram30_right := by decide +kernel

private def box36647_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram30_left.bind (run row36647Orientation.signs 8 0x70547083879274929842504240818120821092a682a681a680658194a9848564916486549154a452))).map Grid.toRows)
private def box36647_4_gram31_run0 : Option (Grid 11) := box36647_4_gram31_run0Rows.map Grid.ofRows
private theorem box36647_4_gram31_run0_eq : (box36647_4_gram30_left.bind (run row36647Orientation.signs 8 0x70547083879274929842504240818120821092a682a681a680658194a9848564916486549154a452)) = box36647_4_gram31_run0 := by decide +kernel

private def box36647_4_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram31_run0.bind (run row36647Orientation.signs 8 0x70547083879274929842504240818120821092a682a681a6))).map Grid.toRows)
private def box36647_4_gram31_run8 : Option (Grid 11) := box36647_4_gram31_run8Rows.map Grid.ofRows
private theorem box36647_4_gram31_run8_eq : (box36647_4_gram31_run0.bind (run row36647Orientation.signs 8 0x70547083879274929842504240818120821092a682a681a6)) = box36647_4_gram31_run8 := by decide +kernel

private def box36647_4_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram31_run8.bind (run row36647Orientation.signs 4 0x7054708387927492))).map Grid.toRows)
private def box36647_4_gram31_run16 : Option (Grid 11) := box36647_4_gram31_run16Rows.map Grid.ofRows
private theorem box36647_4_gram31_run16_eq : (box36647_4_gram31_run8.bind (run row36647Orientation.signs 4 0x7054708387927492)) = box36647_4_gram31_run16 := by decide +kernel

private theorem box36647_4_gram31_run : box36647_4_gram30_left.bind (run row36647Orientation.signs 20 0x70547083879274929842504240818120821092a682a681a680658194a9848564916486549154a452) = box36647_4_gram31_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x70547083879274929842504240818120821092a682a681a680658194a9848564916486549154a452 box36647_4_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x70547083879274929842504240818120821092a682a681a6 box36647_4_gram31_run8_eq (box36647_4_gram31_run16_eq))

def box36647_4_gram31 : Tree 11 := .close 20 0x70547083879274929842504240818120821092a682a681a680658194a9848564916486549154a452
private theorem box36647_4_gram31_checked : box36647_4_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram31_run (by decide +kernel)

private def box36647_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram30_right.bind (run row36647Orientation.signs 8 0x4275724374924382821092a682a681a64265a165806586948194a9849164865491546154a45264524251))).map Grid.toRows)
private def box36647_4_gram32_run0 : Option (Grid 11) := box36647_4_gram32_run0Rows.map Grid.ofRows
private theorem box36647_4_gram32_run0_eq : (box36647_4_gram30_right.bind (run row36647Orientation.signs 8 0x4275724374924382821092a682a681a64265a165806586948194a9849164865491546154a45264524251)) = box36647_4_gram32_run0 := by decide +kernel

private def box36647_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram32_run0.bind (run row36647Orientation.signs 8 0x4275724374924382821092a682a681a64265a165806586948194))).map Grid.toRows)
private def box36647_4_gram32_run8 : Option (Grid 11) := box36647_4_gram32_run8Rows.map Grid.ofRows
private theorem box36647_4_gram32_run8_eq : (box36647_4_gram32_run0.bind (run row36647Orientation.signs 8 0x4275724374924382821092a682a681a64265a165806586948194)) = box36647_4_gram32_run8 := by decide +kernel

private def box36647_4_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram32_run8.bind (run row36647Orientation.signs 5 0x42757243749243828210))).map Grid.toRows)
private def box36647_4_gram32_run16 : Option (Grid 11) := box36647_4_gram32_run16Rows.map Grid.ofRows
private theorem box36647_4_gram32_run16_eq : (box36647_4_gram32_run8.bind (run row36647Orientation.signs 5 0x42757243749243828210)) = box36647_4_gram32_run16 := by decide +kernel

private theorem box36647_4_gram32_run : box36647_4_gram30_right.bind (run row36647Orientation.signs 21 0x4275724374924382821092a682a681a64265a165806586948194a9849164865491546154a45264524251) = box36647_4_gram32_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x4275724374924382821092a682a681a64265a165806586948194a9849164865491546154a45264524251 box36647_4_gram32_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x4275724374924382821092a682a681a64265a165806586948194 box36647_4_gram32_run8_eq (box36647_4_gram32_run16_eq))

def box36647_4_gram32 : Tree 11 := .close 21 0x4275724374924382821092a682a681a64265a165806586948194a9849164865491546154a45264524251
private theorem box36647_4_gram32_checked : box36647_4_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram32_run (by decide +kernel)

def box36647_4_gram30 : Tree 11 := .split 16 0x85a6865485a686546052506185a686546052502185a642a6a265216561546152 4 5 (29759997443728) box36647_4_gram31 box36647_4_gram32
private theorem box36647_4_gram30_checked : box36647_4_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram30_run box36647_4_gram30_left_eq box36647_4_gram30_right_eq box36647_4_gram31_checked box36647_4_gram32_checked

def box36647_4_gram28 : Tree 11 := .split 10 0x321031203210312086a4a4652165869495646154 5 6 (81023708771912) box36647_4_gram29 box36647_4_gram30
private theorem box36647_4_gram28_checked : box36647_4_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram28_run box36647_4_gram28_left_eq box36647_4_gram28_right_eq box36647_4_gram29_checked box36647_4_gram30_checked

private def box36647_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram27_right.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120321021a64265a1658194986491646154))).map Grid.toRows)
private def box36647_4_gram33_run0 : Option (Grid 11) := box36647_4_gram33_run0Rows.map Grid.ofRows
private theorem box36647_4_gram33_run0_eq : (box36647_4_gram27_right.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120321021a64265a1658194986491646154)) = box36647_4_gram33_run0 := by decide +kernel

private def box36647_4_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram33_run0.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120))).map Grid.toRows)
private def box36647_4_gram33_run8 : Option (Grid 11) := box36647_4_gram33_run8Rows.map Grid.ofRows
private theorem box36647_4_gram33_run8_eq : (box36647_4_gram33_run0.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120)) = box36647_4_gram33_run8 := by decide +kernel

private def box36647_4_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram33_run8.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a16580658694819498648564916472546154749264526152))).map Grid.toRows)
private def box36647_4_gram33_run16 : Option (Grid 11) := box36647_4_gram33_run16Rows.map Grid.ofRows
private theorem box36647_4_gram33_run16_eq : (box36647_4_gram33_run8.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a16580658694819498648564916472546154749264526152)) = box36647_4_gram33_run16 := by decide +kernel

private def box36647_4_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram33_run16.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194))).map Grid.toRows)
private def box36647_4_gram33_run24 : Option (Grid 11) := box36647_4_gram33_run24Rows.map Grid.ofRows
private theorem box36647_4_gram33_run24_eq : (box36647_4_gram33_run16.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194)) = box36647_4_gram33_run24 := by decide +kernel

private def box36647_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram33_run24.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a6))).map Grid.toRows)
private def box36647_4_gram33_run32 : Option (Grid 11) := box36647_4_gram33_run32Rows.map Grid.ofRows
private theorem box36647_4_gram33_run32_eq : (box36647_4_gram33_run24.bind (run row36647Orientation.signs 8 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a6)) = box36647_4_gram33_run32 := by decide +kernel

private def box36647_4_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram33_run32.bind (run row36647Orientation.signs 8 0x7230329882a6328498649264705482737492937243728742))).map Grid.toRows)
private def box36647_4_gram33_run40 : Option (Grid 11) := box36647_4_gram33_run40Rows.map Grid.ofRows
private theorem box36647_4_gram33_run40_eq : (box36647_4_gram33_run32.bind (run row36647Orientation.signs 8 0x7230329882a6328498649264705482737492937243728742)) = box36647_4_gram33_run40 := by decide +kernel

private def box36647_4_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram33_run40.bind (run row36647Orientation.signs 4 0x7230329882a63284))).map Grid.toRows)
private def box36647_4_gram33_run48 : Option (Grid 11) := box36647_4_gram33_run48Rows.map Grid.ofRows
private theorem box36647_4_gram33_run48_eq : (box36647_4_gram33_run40.bind (run row36647Orientation.signs 4 0x7230329882a63284)) = box36647_4_gram33_run48 := by decide +kernel

private theorem box36647_4_gram33_run : box36647_4_gram27_right.bind (run row36647Orientation.signs 52 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120321021a64265a1658194986491646154) = box36647_4_gram33_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120321021a64265a1658194986491646154 box36647_4_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120 box36647_4_gram33_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a16580658694819498648564916472546154749264526152 box36647_4_gram33_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194 box36647_4_gram33_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a6 box36647_4_gram33_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x7230329882a6328498649264705482737492937243728742 box36647_4_gram33_run40_eq (box36647_4_gram33_run48_eq))))))

def box36647_4_gram33 : Tree 11 := .close 52 0x7230329882a632849864926470548273749293724372874286a192514051954150218210321082a681a621a6a2654265a165806586948194986485649164725461547492645261526052654286a192516051954150213120321021a64265a1658194986491646154
private theorem box36647_4_gram33_checked : box36647_4_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram33_run (by decide +kernel)

def box36647_4_gram27 : Tree 11 := .split 8 0x31206194915443a8a4659564a4524251 4 6 (-170735203596236) box36647_4_gram28 box36647_4_gram33
private theorem box36647_4_gram27_checked : box36647_4_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram27_run box36647_4_gram27_left_eq box36647_4_gram27_right_eq box36647_4_gram28_checked box36647_4_gram33_checked

def box36647_4_gram21 : Tree 11 := .split 5 0x426542a6a26521656152 4 5 (16944069611682) box36647_4_gram22 box36647_4_gram27
private theorem box36647_4_gram21_checked : box36647_4_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram21_run box36647_4_gram21_left_eq box36647_4_gram21_right_eq box36647_4_gram22_checked box36647_4_gram27_checked

def box36647_4_gram11 : Tree 11 := .split 2 0x21a66152 5 6 (68207780939866) box36647_4_gram12 box36647_4_gram21
private theorem box36647_4_gram11_checked : box36647_4_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram11_run box36647_4_gram11_left_eq box36647_4_gram11_right_eq box36647_4_gram12_checked box36647_4_gram21_checked

def box36647_4_gram5 : Tree 11 := .split 7 0x21a66194915442a6a49686949564 5 6 (42575925275774) box36647_4_gram6 box36647_4_gram11
theorem box36647_4_gram5_checked : box36647_4_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram5_run box36647_4_gram5_left_eq box36647_4_gram5_right_eq box36647_4_gram6_checked box36647_4_gram11_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
