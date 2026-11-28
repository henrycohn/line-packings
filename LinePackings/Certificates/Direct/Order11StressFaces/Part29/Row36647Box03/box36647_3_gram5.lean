module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
private def box36647_3_gram5_run0 : Option (Grid 11) := box36647_3_gram5_run0Rows.map Grid.ofRows
private theorem box36647_3_gram5_run0_eq : (box36647_3_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_3_gram5_run0 := by decide +kernel

private theorem box36647_3_gram5_run : box36647_3_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_3_gram5_run0 :=
  box36647_3_gram5_run0_eq

private def box36647_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram5_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram5_left : Option (Grid 11) := box36647_3_gram5_leftRows.map Grid.ofRows
private theorem box36647_3_gram5_left_eq : splitChild? row36647Orientation.signs box36647_3_gram5_run0 0 0 5 6 (41571745234831) false = box36647_3_gram5_left := by decide +kernel

private def box36647_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram5_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram5_right : Option (Grid 11) := box36647_3_gram5_rightRows.map Grid.ofRows
private theorem box36647_3_gram5_right_eq : splitChild? row36647Orientation.signs box36647_3_gram5_run0 0 0 5 6 (41571745234831) true = box36647_3_gram5_right := by decide +kernel

private def box36647_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram5_left.bind (run row36647Orientation.signs 8 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194915465a2a45221a661a5a26542659564))).map Grid.toRows)
private def box36647_3_gram6_run0 : Option (Grid 11) := box36647_3_gram6_run0Rows.map Grid.ofRows
private theorem box36647_3_gram6_run0_eq : (box36647_3_gram5_left.bind (run row36647Orientation.signs 8 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194915465a2a45221a661a5a26542659564)) = box36647_3_gram6_run0 := by decide +kernel

private def box36647_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram6_run0.bind (run row36647Orientation.signs 8 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194))).map Grid.toRows)
private def box36647_3_gram6_run8 : Option (Grid 11) := box36647_3_gram6_run8Rows.map Grid.ofRows
private theorem box36647_3_gram6_run8_eq : (box36647_3_gram6_run0.bind (run row36647Orientation.signs 8 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194)) = box36647_3_gram6_run8 := by decide +kernel

private def box36647_3_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram6_run8.bind (run row36647Orientation.signs 8 0x321065a231203210a26565a23120321043a8a465))).map Grid.toRows)
private def box36647_3_gram6_run16 : Option (Grid 11) := box36647_3_gram6_run16Rows.map Grid.ofRows
private theorem box36647_3_gram6_run16_eq : (box36647_3_gram6_run8.bind (run row36647Orientation.signs 8 0x321065a231203210a26565a23120321043a8a465)) = box36647_3_gram6_run16 := by decide +kernel

private def box36647_3_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram6_run16.bind (run row36647Orientation.signs 2 0x321065a2))).map Grid.toRows)
private def box36647_3_gram6_run24 : Option (Grid 11) := box36647_3_gram6_run24Rows.map Grid.ofRows
private theorem box36647_3_gram6_run24_eq : (box36647_3_gram6_run16.bind (run row36647Orientation.signs 2 0x321065a2)) = box36647_3_gram6_run24 := by decide +kernel

private theorem box36647_3_gram6_run : box36647_3_gram5_left.bind (run row36647Orientation.signs 26 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194915465a2a45221a661a5a26542659564) = box36647_3_gram6_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194915465a2a45221a661a5a26542659564 box36647_3_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194 box36647_3_gram6_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x321065a231203210a26565a23120321043a8a465 box36647_3_gram6_run16_eq (box36647_3_gram6_run24_eq)))

private def box36647_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram6_run24 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram6_left : Option (Grid 11) := box36647_3_gram6_leftRows.map Grid.ofRows
private theorem box36647_3_gram6_left_eq : splitChild? row36647Orientation.signs box36647_3_gram6_run24 0 0 4 5 (15844170408247) false = box36647_3_gram6_left := by decide +kernel

private def box36647_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram6_run24 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram6_right : Option (Grid 11) := box36647_3_gram6_rightRows.map Grid.ofRows
private theorem box36647_3_gram6_right_eq : splitChild? row36647Orientation.signs box36647_3_gram6_run24 0 0 4 5 (15844170408247) true = box36647_3_gram6_right := by decide +kernel

private def box36647_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram6_left.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a06260525021a4654265a165216561949154))).map Grid.toRows)
private def box36647_3_gram7_run0 : Option (Grid 11) := box36647_3_gram7_run0Rows.map Grid.ofRows
private theorem box36647_3_gram7_run0_eq : (box36647_3_gram6_left.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a06260525021a4654265a165216561949154)) = box36647_3_gram7_run0 := by decide +kernel

private def box36647_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram7_run0.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a062))).map Grid.toRows)
private def box36647_3_gram7_run8 : Option (Grid 11) := box36647_3_gram7_run8Rows.map Grid.ofRows
private theorem box36647_3_gram7_run8_eq : (box36647_3_gram7_run0.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a062)) = box36647_3_gram7_run8 := by decide +kernel

private def box36647_3_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram7_run8.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254))).map Grid.toRows)
private def box36647_3_gram7_run16 : Option (Grid 11) := box36647_3_gram7_run16Rows.map Grid.ofRows
private theorem box36647_3_gram7_run16_eq : (box36647_3_gram7_run8.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254)) = box36647_3_gram7_run16 := by decide +kernel

private def box36647_3_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram7_run16.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372))).map Grid.toRows)
private def box36647_3_gram7_run24 : Option (Grid 11) := box36647_3_gram7_run24Rows.map Grid.ofRows
private theorem box36647_3_gram7_run24_eq : (box36647_3_gram7_run16.bind (run row36647Orientation.signs 8 0x325121303120321032a53165a384537474926372)) = box36647_3_gram7_run24 := by decide +kernel

private def box36647_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram7_run24.bind (run row36647Orientation.signs 2 0x32512130))).map Grid.toRows)
private def box36647_3_gram7_run32 : Option (Grid 11) := box36647_3_gram7_run32Rows.map Grid.ofRows
private theorem box36647_3_gram7_run32_eq : (box36647_3_gram7_run24.bind (run row36647Orientation.signs 2 0x32512130)) = box36647_3_gram7_run32 := by decide +kernel

private theorem box36647_3_gram7_run : box36647_3_gram6_left.bind (run row36647Orientation.signs 34 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a06260525021a4654265a165216561949154) = box36647_3_gram7_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a06260525021a4654265a165216561949154 box36647_3_gram7_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a062 box36647_3_gram7_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254 box36647_3_gram7_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x325121303120321032a53165a384537474926372 box36647_3_gram7_run24_eq (box36647_3_gram7_run32_eq))))

def box36647_3_gram7 : Tree 11 := .close 34 0x325121303120321032a53165a384537474926372437231a043a892767694a38476547254749243727254749292a6a984a964a06260525021a4654265a165216561949154
private theorem box36647_3_gram7_checked : box36647_3_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram7_run (by decide +kernel)

private def box36647_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram6_right.bind (run row36647Orientation.signs 8 0x9154a062605240515021a46595644251))).map Grid.toRows)
private def box36647_3_gram8_run0 : Option (Grid 11) := box36647_3_gram8_run0Rows.map Grid.ofRows
private theorem box36647_3_gram8_run0_eq : (box36647_3_gram6_right.bind (run row36647Orientation.signs 8 0x9154a062605240515021a46595644251)) = box36647_3_gram8_run0 := by decide +kernel

private theorem box36647_3_gram8_run : box36647_3_gram6_right.bind (run row36647Orientation.signs 8 0x9154a062605240515021a46595644251) = box36647_3_gram8_run0 :=
  box36647_3_gram8_run0_eq

private def box36647_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram8_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram8_left : Option (Grid 11) := box36647_3_gram8_leftRows.map Grid.ofRows
private theorem box36647_3_gram8_left_eq : splitChild? row36647Orientation.signs box36647_3_gram8_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram8_left := by decide +kernel

private def box36647_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram8_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram8_right : Option (Grid 11) := box36647_3_gram8_rightRows.map Grid.ofRows
private theorem box36647_3_gram8_right_eq : splitChild? row36647Orientation.signs box36647_3_gram8_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram8_right := by decide +kernel

private def box36647_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram8_left.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a4654265a165216586a486946194a9649564))).map Grid.toRows)
private def box36647_3_gram9_run0 : Option (Grid 11) := box36647_3_gram9_run0Rows.map Grid.ofRows
private theorem box36647_3_gram9_run0_eq : (box36647_3_gram8_left.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a4654265a165216586a486946194a9649564)) = box36647_3_gram9_run0 := by decide +kernel

private def box36647_3_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram9_run0.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a465))).map Grid.toRows)
private def box36647_3_gram9_run8 : Option (Grid 11) := box36647_3_gram9_run8Rows.map Grid.ofRows
private theorem box36647_3_gram9_run8_eq : (box36647_3_gram9_run0.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a465)) = box36647_3_gram9_run8 := by decide +kernel

private def box36647_3_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram9_run8.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492))).map Grid.toRows)
private def box36647_3_gram9_run16 : Option (Grid 11) := box36647_3_gram9_run16Rows.map Grid.ofRows
private theorem box36647_3_gram9_run16_eq : (box36647_3_gram9_run8.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492)) = box36647_3_gram9_run16 := by decide +kernel

private def box36647_3_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram9_run16.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a67496))).map Grid.toRows)
private def box36647_3_gram9_run24 : Option (Grid 11) := box36647_3_gram9_run24Rows.map Grid.ofRows
private theorem box36647_3_gram9_run24_eq : (box36647_3_gram9_run16.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a67496)) = box36647_3_gram9_run24 := by decide +kernel

private def box36647_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram9_run24.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a1))).map Grid.toRows)
private def box36647_3_gram9_run32 : Option (Grid 11) := box36647_3_gram9_run32Rows.map Grid.ofRows
private theorem box36647_3_gram9_run32_eq : (box36647_3_gram9_run24.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a1)) = box36647_3_gram9_run32 := by decide +kernel

private def box36647_3_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram9_run32.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864))).map Grid.toRows)
private def box36647_3_gram9_run40 : Option (Grid 11) := box36647_3_gram9_run40Rows.map Grid.ofRows
private theorem box36647_3_gram9_run40_eq : (box36647_3_gram9_run32.bind (run row36647Orientation.signs 8 0x607576945074708380737492809290726072874270a182a69276a76576949864)) = box36647_3_gram9_run40 := by decide +kernel

private def box36647_3_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram9_run40.bind (run row36647Orientation.signs 8 0x60757694507470838073749280929072))).map Grid.toRows)
private def box36647_3_gram9_run48 : Option (Grid 11) := box36647_3_gram9_run48Rows.map Grid.ofRows
private theorem box36647_3_gram9_run48_eq : (box36647_3_gram9_run40.bind (run row36647Orientation.signs 8 0x60757694507470838073749280929072)) = box36647_3_gram9_run48 := by decide +kernel

private theorem box36647_3_gram9_run : box36647_3_gram8_left.bind (run row36647Orientation.signs 56 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a4654265a165216586a486946194a9649564) = box36647_3_gram9_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a4654265a165216586a486946194a9649564 box36647_3_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a465 box36647_3_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492 box36647_3_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a67496 box36647_3_gram9_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a1 box36647_3_gram9_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x607576945074708380737492809290726072874270a182a69276a76576949864 box36647_3_gram9_run40_eq (box36647_3_gram9_run48_eq))))))

def box36647_3_gram9 : Tree 11 := .close 56 0x607576945074708380737492809290726072874270a182a69276a76576949864865476547254715470837492874290a19041804182a985a692a682a681a674967694a984a96498648654765472547492a06260524051502185a692a67495a4654265a165216586a486946194a9649564
private theorem box36647_3_gram9_checked : box36647_3_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram9_run (by decide +kernel)

private def box36647_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram8_right.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165216581946194a9649864956485649164))).map Grid.toRows)
private def box36647_3_gram10_run0 : Option (Grid 11) := box36647_3_gram10_run0Rows.map Grid.ofRows
private theorem box36647_3_gram10_run0_eq : (box36647_3_gram8_right.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165216581946194a9649864956485649164)) = box36647_3_gram10_run0 := by decide +kernel

private def box36647_3_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram10_run0.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165))).map Grid.toRows)
private def box36647_3_gram10_run8 : Option (Grid 11) := box36647_3_gram10_run8Rows.map Grid.ofRows
private theorem box36647_3_gram10_run8_eq : (box36647_3_gram10_run0.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165)) = box36647_3_gram10_run8 := by decide +kernel

private def box36647_3_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram10_run8.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251))).map Grid.toRows)
private def box36647_3_gram10_run16 : Option (Grid 11) := box36647_3_gram10_run16Rows.map Grid.ofRows
private theorem box36647_3_gram10_run16_eq : (box36647_3_gram10_run8.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251)) = box36647_3_gram10_run16 := by decide +kernel

private def box36647_3_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram10_run16.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654))).map Grid.toRows)
private def box36647_3_gram10_run24 : Option (Grid 11) := box36647_3_gram10_run24Rows.map Grid.ofRows
private theorem box36647_3_gram10_run24_eq : (box36647_3_gram10_run16.bind (run row36647Orientation.signs 8 0x90759574507470547083807374928742904182a980a97496928698647654)) = box36647_3_gram10_run24 := by decide +kernel

private def box36647_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram10_run24.bind (run row36647Orientation.signs 7 0x9075957450747054708380737492))).map Grid.toRows)
private def box36647_3_gram10_run32 : Option (Grid 11) := box36647_3_gram10_run32Rows.map Grid.ofRows
private theorem box36647_3_gram10_run32_eq : (box36647_3_gram10_run24.bind (run row36647Orientation.signs 7 0x9075957450747054708380737492)) = box36647_3_gram10_run32 := by decide +kernel

private theorem box36647_3_gram10_run : box36647_3_gram8_right.bind (run row36647Orientation.signs 39 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165216581946194a9649864956485649164) = box36647_3_gram10_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165216581946194a9649864956485649164 box36647_3_gram10_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165 box36647_3_gram10_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251 box36647_3_gram10_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x90759574507470547083807374928742904182a980a97496928698647654 box36647_3_gram10_run24_eq (box36647_3_gram10_run32_eq))))

def box36647_3_gram10 : Tree 11 := .close 39 0x90759574507470547083807374928742904182a980a97496928698647654725476927492a062605286a190a19251605140519041a021502182a54265a165216581946194a9649864956485649164
private theorem box36647_3_gram10_checked : box36647_3_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram10_run (by decide +kernel)

def box36647_3_gram8 : Tree 11 := .split 8 0x9154a062605240515021a46595644251 4 6 (-170209619367750) box36647_3_gram9 box36647_3_gram10
private theorem box36647_3_gram8_checked : box36647_3_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram8_run box36647_3_gram8_left_eq box36647_3_gram8_right_eq box36647_3_gram9_checked box36647_3_gram10_checked

def box36647_3_gram6 : Tree 11 := .split 26 0x321065a231203210a26565a23120321043a8a465a26565a2a452312042a6a26521656194915465a2a45221a661a5a26542659564 4 5 (15844170408247) box36647_3_gram7 box36647_3_gram8
private theorem box36647_3_gram6_checked : box36647_3_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram6_run box36647_3_gram6_left_eq box36647_3_gram6_right_eq box36647_3_gram7_checked box36647_3_gram8_checked

private def box36647_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram5_right.bind (run row36647Orientation.signs 3 0x615221a66152))).map Grid.toRows)
private def box36647_3_gram11_run0 : Option (Grid 11) := box36647_3_gram11_run0Rows.map Grid.ofRows
private theorem box36647_3_gram11_run0_eq : (box36647_3_gram5_right.bind (run row36647Orientation.signs 3 0x615221a66152)) = box36647_3_gram11_run0 := by decide +kernel

private theorem box36647_3_gram11_run : box36647_3_gram5_right.bind (run row36647Orientation.signs 3 0x615221a66152) = box36647_3_gram11_run0 :=
  box36647_3_gram11_run0_eq

private def box36647_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram11_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram11_left : Option (Grid 11) := box36647_3_gram11_leftRows.map Grid.ofRows
private theorem box36647_3_gram11_left_eq : splitChild? row36647Orientation.signs box36647_3_gram11_run0 0 0 4 5 (15844170408247) false = box36647_3_gram11_left := by decide +kernel

private def box36647_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram11_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram11_right : Option (Grid 11) := box36647_3_gram11_rightRows.map Grid.ofRows
private theorem box36647_3_gram11_right_eq : splitChild? row36647Orientation.signs box36647_3_gram11_run0 0 0 4 5 (15844170408247) true = box36647_3_gram11_right := by decide +kernel

private def box36647_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_3_gram12_run0 : Option (Grid 11) := box36647_3_gram12_run0Rows.map Grid.ofRows
private theorem box36647_3_gram12_run0_eq : (box36647_3_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_3_gram12_run0 := by decide +kernel

private theorem box36647_3_gram12_run : box36647_3_gram11_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_3_gram12_run0 :=
  box36647_3_gram12_run0_eq

private def box36647_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram12_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram12_left : Option (Grid 11) := box36647_3_gram12_leftRows.map Grid.ofRows
private theorem box36647_3_gram12_left_eq : splitChild? row36647Orientation.signs box36647_3_gram12_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram12_left := by decide +kernel

private def box36647_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram12_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram12_right : Option (Grid 11) := box36647_3_gram12_rightRows.map Grid.ofRows
private theorem box36647_3_gram12_right_eq : splitChild? row36647Orientation.signs box36647_3_gram12_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram12_right := by decide +kernel

private def box36647_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram12_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a585649154a452312085a621a64265869461949564))).map Grid.toRows)
private def box36647_3_gram13_run0 : Option (Grid 11) := box36647_3_gram13_run0Rows.map Grid.ofRows
private theorem box36647_3_gram13_run0_eq : (box36647_3_gram12_left.bind (run row36647Orientation.signs 8 0x85a6865485a686a585649154a452312085a621a64265869461949564)) = box36647_3_gram13_run0 := by decide +kernel

private def box36647_3_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram13_run0.bind (run row36647Orientation.signs 6 0x85a6865485a686a585649154))).map Grid.toRows)
private def box36647_3_gram13_run8 : Option (Grid 11) := box36647_3_gram13_run8Rows.map Grid.ofRows
private theorem box36647_3_gram13_run8_eq : (box36647_3_gram13_run0.bind (run row36647Orientation.signs 6 0x85a6865485a686a585649154)) = box36647_3_gram13_run8 := by decide +kernel

private theorem box36647_3_gram13_run : box36647_3_gram12_left.bind (run row36647Orientation.signs 14 0x85a6865485a686a585649154a452312085a621a64265869461949564) = box36647_3_gram13_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6865485a686a585649154a452312085a621a64265869461949564 box36647_3_gram13_run0_eq (box36647_3_gram13_run8_eq)

private def box36647_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram13_run8 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram13_left : Option (Grid 11) := box36647_3_gram13_leftRows.map Grid.ofRows
private theorem box36647_3_gram13_left_eq : splitChild? row36647Orientation.signs box36647_3_gram13_run8 0 0 5 6 (67299320061414) false = box36647_3_gram13_left := by decide +kernel

private def box36647_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram13_run8 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram13_right : Option (Grid 11) := box36647_3_gram13_rightRows.map Grid.ofRows
private theorem box36647_3_gram13_right_eq : splitChild? row36647Orientation.signs box36647_3_gram13_run8 0 0 5 6 (67299320061414) true = box36647_3_gram13_right := by decide +kernel

private def box36647_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram13_left.bind (run row36647Orientation.signs 8 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051502185a6a465a2658265216595648564))).map Grid.toRows)
private def box36647_3_gram14_run0 : Option (Grid 11) := box36647_3_gram14_run0Rows.map Grid.ofRows
private theorem box36647_3_gram14_run0_eq : (box36647_3_gram13_left.bind (run row36647Orientation.signs 8 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051502185a6a465a2658265216595648564)) = box36647_3_gram14_run0 := by decide +kernel

private def box36647_3_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram14_run0.bind (run row36647Orientation.signs 8 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051))).map Grid.toRows)
private def box36647_3_gram14_run8 : Option (Grid 11) := box36647_3_gram14_run8Rows.map Grid.ofRows
private theorem box36647_3_gram14_run8_eq : (box36647_3_gram14_run0.bind (run row36647Orientation.signs 8 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051)) = box36647_3_gram14_run8 := by decide +kernel

private def box36647_3_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram14_run8.bind (run row36647Orientation.signs 8 0x5210509795869574865470838073879274928092904185a6))).map Grid.toRows)
private def box36647_3_gram14_run16 : Option (Grid 11) := box36647_3_gram14_run16Rows.map Grid.ofRows
private theorem box36647_3_gram14_run16_eq : (box36647_3_gram14_run8.bind (run row36647Orientation.signs 8 0x5210509795869574865470838073879274928092904185a6)) = box36647_3_gram14_run16 := by decide +kernel

private def box36647_3_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram14_run16.bind (run row36647Orientation.signs 4 0x5210509795869574))).map Grid.toRows)
private def box36647_3_gram14_run24 : Option (Grid 11) := box36647_3_gram14_run24Rows.map Grid.ofRows
private theorem box36647_3_gram14_run24_eq : (box36647_3_gram14_run16.bind (run row36647Orientation.signs 4 0x5210509795869574)) = box36647_3_gram14_run24 := by decide +kernel

private theorem box36647_3_gram14_run : box36647_3_gram13_left.bind (run row36647Orientation.signs 28 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051502185a6a465a2658265216595648564) = box36647_3_gram14_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051502185a6a465a2658265216595648564 box36647_3_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051 box36647_3_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x5210509795869574865470838073879274928092904185a6 box36647_3_gram14_run16_eq (box36647_3_gram14_run24_eq)))

def box36647_3_gram14 : Tree 11 := .close 28 0x5210509795869574865470838073879274928092904185a692a682a6a984a9649864865491544051502185a6a465a2658265216595648564
private theorem box36647_3_gram14_checked : box36647_3_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram14_run (by decide +kernel)

private def box36647_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram13_right.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120321085a642a6a465a265426521658654))).map Grid.toRows)
private def box36647_3_gram15_run0 : Option (Grid 11) := box36647_3_gram15_run0Rows.map Grid.ofRows
private theorem box36647_3_gram15_run0_eq : (box36647_3_gram13_right.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120321085a642a6a465a265426521658654)) = box36647_3_gram15_run0 := by decide +kernel

private def box36647_3_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram15_run0.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120))).map Grid.toRows)
private def box36647_3_gram15_run8 : Option (Grid 11) := box36647_3_gram15_run8Rows.map Grid.ofRows
private theorem box36647_3_gram15_run8_eq : (box36647_3_gram15_run0.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120)) = box36647_3_gram15_run8 := by decide +kernel

private def box36647_3_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram15_run8.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a986))).map Grid.toRows)
private def box36647_3_gram15_run16 : Option (Grid 11) := box36647_3_gram15_run16Rows.map Grid.ofRows
private theorem box36647_3_gram15_run16_eq : (box36647_3_gram15_run8.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a986)) = box36647_3_gram15_run16 := by decide +kernel

private def box36647_3_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram15_run16.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a3928092938293729041))).map Grid.toRows)
private def box36647_3_gram15_run24 : Option (Grid 11) := box36647_3_gram15_run24Rows.map Grid.ofRows
private theorem box36647_3_gram15_run24_eq : (box36647_3_gram15_run16.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a3928092938293729041)) = box36647_3_gram15_run24 := by decide +kernel

private def box36647_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram15_run24.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254))).map Grid.toRows)
private def box36647_3_gram15_run32 : Option (Grid 11) := box36647_3_gram15_run32Rows.map Grid.ofRows
private theorem box36647_3_gram15_run32_eq : (box36647_3_gram15_run24.bind (run row36647Orientation.signs 8 0x8273874374924382437287428210321043a8329782a6819486547254)) = box36647_3_gram15_run32 := by decide +kernel

private def box36647_3_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram15_run32.bind (run row36647Orientation.signs 6 0x827387437492438243728742))).map Grid.toRows)
private def box36647_3_gram15_run40 : Option (Grid 11) := box36647_3_gram15_run40Rows.map Grid.ofRows
private theorem box36647_3_gram15_run40_eq : (box36647_3_gram15_run32.bind (run row36647Orientation.signs 6 0x827387437492438243728742)) = box36647_3_gram15_run40 := by decide +kernel

private theorem box36647_3_gram15_run : box36647_3_gram13_right.bind (run row36647Orientation.signs 46 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120321085a642a6a465a265426521658654) = box36647_3_gram15_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120321085a642a6a465a265426521658654 box36647_3_gram15_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120 box36647_3_gram15_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a986 box36647_3_gram15_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a3928092938293729041 box36647_3_gram15_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x8273874374924382437287428210321043a8329782a6819486547254 box36647_3_gram15_run32_eq (box36647_3_gram15_run40_eq)))))

def box36647_3_gram15 : Tree 11 := .close 46 0x8273874374924382437287428210321043a8329782a6819486547254915480547492a392809293829372904180413120321085a692a682a681a6a98695868265a98498648654405150213120321085a642a6a465a265426521658654
private theorem box36647_3_gram15_checked : box36647_3_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram15_run (by decide +kernel)

def box36647_3_gram13 : Tree 11 := .split 14 0x85a6865485a686a585649154a452312085a621a64265869461949564 5 6 (67299320061414) box36647_3_gram14 box36647_3_gram15
private theorem box36647_3_gram13_checked : box36647_3_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram13_run box36647_3_gram13_left_eq box36647_3_gram13_right_eq box36647_3_gram14_checked box36647_3_gram15_checked

private def box36647_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram12_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021a66194986495648564))).map Grid.toRows)
private def box36647_3_gram16_run0 : Option (Grid 11) := box36647_3_gram16_run0Rows.map Grid.ofRows
private theorem box36647_3_gram16_run0_eq : (box36647_3_gram12_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021a66194986495648564)) = box36647_3_gram16_run0 := by decide +kernel

private def box36647_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram16_run0.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_3_gram16_run8 : Option (Grid 11) := box36647_3_gram16_run8Rows.map Grid.ofRows
private theorem box36647_3_gram16_run8_eq : (box36647_3_gram16_run0.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_3_gram16_run8 := by decide +kernel

private theorem box36647_3_gram16_run : box36647_3_gram12_right.bind (run row36647Orientation.signs 11 0x32103120321031203210312021a66194986495648564) = box36647_3_gram16_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x32103120321031203210312021a66194986495648564 box36647_3_gram16_run0_eq (box36647_3_gram16_run8_eq)

private def box36647_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram16_run8 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram16_left : Option (Grid 11) := box36647_3_gram16_leftRows.map Grid.ofRows
private theorem box36647_3_gram16_left_eq : splitChild? row36647Orientation.signs box36647_3_gram16_run8 0 0 5 6 (67299320061414) false = box36647_3_gram16_left := by decide +kernel

private def box36647_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram16_run8 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram16_right : Option (Grid 11) := box36647_3_gram16_rightRows.map Grid.ofRows
private theorem box36647_3_gram16_right_eq : splitChild? row36647Orientation.signs box36647_3_gram16_run8 0 0 5 6 (67299320061414) true = box36647_3_gram16_right := by decide +kernel

private def box36647_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram16_left.bind (run row36647Orientation.signs 8 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152))).map Grid.toRows)
private def box36647_3_gram17_run0 : Option (Grid 11) := box36647_3_gram17_run0Rows.map Grid.ofRows
private theorem box36647_3_gram17_run0_eq : (box36647_3_gram16_left.bind (run row36647Orientation.signs 8 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152)) = box36647_3_gram17_run0 := by decide +kernel

private def box36647_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram17_run0.bind (run row36647Orientation.signs 8 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465))).map Grid.toRows)
private def box36647_3_gram17_run8 : Option (Grid 11) := box36647_3_gram17_run8Rows.map Grid.ofRows
private theorem box36647_3_gram17_run8_eq : (box36647_3_gram17_run0.bind (run row36647Orientation.signs 8 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465)) = box36647_3_gram17_run8 := by decide +kernel

private def box36647_3_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram17_run8.bind (run row36647Orientation.signs 8 0x907595745074708380737492809290728742725470838273879274928092904182a992a6))).map Grid.toRows)
private def box36647_3_gram17_run16 : Option (Grid 11) := box36647_3_gram17_run16Rows.map Grid.ofRows
private theorem box36647_3_gram17_run16_eq : (box36647_3_gram17_run8.bind (run row36647Orientation.signs 8 0x907595745074708380737492809290728742725470838273879274928092904182a992a6)) = box36647_3_gram17_run16 := by decide +kernel

private def box36647_3_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram17_run16.bind (run row36647Orientation.signs 8 0x9075957450747083807374928092907287427254))).map Grid.toRows)
private def box36647_3_gram17_run24 : Option (Grid 11) := box36647_3_gram17_run24Rows.map Grid.ofRows
private theorem box36647_3_gram17_run24_eq : (box36647_3_gram17_run16.bind (run row36647Orientation.signs 8 0x9075957450747083807374928092907287427254)) = box36647_3_gram17_run24 := by decide +kernel

private def box36647_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram17_run24.bind (run row36647Orientation.signs 2 0x90759574))).map Grid.toRows)
private def box36647_3_gram17_run32 : Option (Grid 11) := box36647_3_gram17_run32Rows.map Grid.ofRows
private theorem box36647_3_gram17_run32_eq : (box36647_3_gram17_run24.bind (run row36647Orientation.signs 2 0x90759574)) = box36647_3_gram17_run32 := by decide +kernel

private theorem box36647_3_gram17_run : box36647_3_gram16_left.bind (run row36647Orientation.signs 34 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152) = box36647_3_gram17_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152 box36647_3_gram17_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465 box36647_3_gram17_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x907595745074708380737492809290728742725470838273879274928092904182a992a6 box36647_3_gram17_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x9075957450747083807374928092907287427254 box36647_3_gram17_run24_eq (box36647_3_gram17_run32_eq))))

def box36647_3_gram17 : Tree 11 := .close 34 0x907595745074708380737492809290728742725470838273879274928092904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152
private theorem box36647_3_gram17_checked : box36647_3_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram17_run (by decide +kernel)

private def box36647_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram16_right.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a140515021a465a2652165819491646152))).map Grid.toRows)
private def box36647_3_gram18_run0 : Option (Grid 11) := box36647_3_gram18_run0Rows.map Grid.ofRows
private theorem box36647_3_gram18_run0_eq : (box36647_3_gram16_right.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a140515021a465a2652165819491646152)) = box36647_3_gram18_run0 := by decide +kernel

private def box36647_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram18_run0.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a1))).map Grid.toRows)
private def box36647_3_gram18_run8 : Option (Grid 11) := box36647_3_gram18_run8Rows.map Grid.ofRows
private theorem box36647_3_gram18_run8_eq : (box36647_3_gram18_run0.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a1)) = box36647_3_gram18_run8 := by decide +kernel

private def box36647_3_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram18_run8.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a6))).map Grid.toRows)
private def box36647_3_gram18_run16 : Option (Grid 11) := box36647_3_gram18_run16Rows.map Grid.ofRows
private theorem box36647_3_gram18_run16_eq : (box36647_3_gram18_run8.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a6)) = box36647_3_gram18_run16 := by decide +kernel

private def box36647_3_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram18_run16.bind (run row36647Orientation.signs 8 0x9075708387925062605182905097708382738792809290727083827387928092806598648273))).map Grid.toRows)
private def box36647_3_gram18_run24 : Option (Grid 11) := box36647_3_gram18_run24Rows.map Grid.ofRows
private theorem box36647_3_gram18_run24_eq : (box36647_3_gram18_run16.bind (run row36647Orientation.signs 8 0x9075708387925062605182905097708382738792809290727083827387928092806598648273)) = box36647_3_gram18_run24 := by decide +kernel

private def box36647_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram18_run24.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092))).map Grid.toRows)
private def box36647_3_gram18_run32 : Option (Grid 11) := box36647_3_gram18_run32Rows.map Grid.ofRows
private theorem box36647_3_gram18_run32_eq : (box36647_3_gram18_run24.bind (run row36647Orientation.signs 8 0x90757083879250626051829050977083827387928092)) = box36647_3_gram18_run32 := by decide +kernel

private def box36647_3_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram18_run32.bind (run row36647Orientation.signs 3 0x907570838792))).map Grid.toRows)
private def box36647_3_gram18_run40 : Option (Grid 11) := box36647_3_gram18_run40Rows.map Grid.ofRows
private theorem box36647_3_gram18_run40_eq : (box36647_3_gram18_run32.bind (run row36647Orientation.signs 3 0x907570838792)) = box36647_3_gram18_run40 := by decide +kernel

private theorem box36647_3_gram18_run : box36647_3_gram16_right.bind (run row36647Orientation.signs 43 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a140515021a465a2652165819491646152) = box36647_3_gram18_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a140515021a465a2652165819491646152 box36647_3_gram18_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a1 box36647_3_gram18_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a6 box36647_3_gram18_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x9075708387925062605182905097708382738792809290727083827387928092806598648273 box36647_3_gram18_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x90757083879250626051829050977083827387928092 box36647_3_gram18_run32_eq (box36647_3_gram18_run40_eq)))))

def box36647_3_gram18 : Tree 11 := .close 43 0x90757083879250626051829050977083827387928092907270838273879280928065986482738792605286a150619041823082a985a692a682a68194a984a9649864605286a140515021a465a2652165819491646152
private theorem box36647_3_gram18_checked : box36647_3_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram18_run (by decide +kernel)

def box36647_3_gram16 : Tree 11 := .split 11 0x32103120321031203210312021a66194986495648564 5 6 (67299320061414) box36647_3_gram17 box36647_3_gram18
private theorem box36647_3_gram16_checked : box36647_3_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram16_run box36647_3_gram16_left_eq box36647_3_gram16_right_eq box36647_3_gram17_checked box36647_3_gram18_checked

def box36647_3_gram12 : Tree 11 := .split 2 0x9154a451 4 6 (-170209619367750) box36647_3_gram13 box36647_3_gram16
private theorem box36647_3_gram12_checked : box36647_3_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram12_run box36647_3_gram12_left_eq box36647_3_gram12_right_eq box36647_3_gram13_checked box36647_3_gram16_checked

private def box36647_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram11_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram19_run0 : Option (Grid 11) := box36647_3_gram19_run0Rows.map Grid.ofRows
private theorem box36647_3_gram19_run0_eq : (box36647_3_gram11_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram19_run0 := by decide +kernel

private theorem box36647_3_gram19_run : box36647_3_gram11_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_3_gram19_run0 :=
  box36647_3_gram19_run0_eq

private def box36647_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram19_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram19_left : Option (Grid 11) := box36647_3_gram19_leftRows.map Grid.ofRows
private theorem box36647_3_gram19_left_eq : splitChild? row36647Orientation.signs box36647_3_gram19_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram19_left := by decide +kernel

private def box36647_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram19_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram19_right : Option (Grid 11) := box36647_3_gram19_rightRows.map Grid.ofRows
private theorem box36647_3_gram19_right_eq : splitChild? row36647Orientation.signs box36647_3_gram19_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram19_right := by decide +kernel

private def box36647_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram19_left.bind (run row36647Orientation.signs 4 0xa45242a6a4968694))).map Grid.toRows)
private def box36647_3_gram20_run0 : Option (Grid 11) := box36647_3_gram20_run0Rows.map Grid.ofRows
private theorem box36647_3_gram20_run0_eq : (box36647_3_gram19_left.bind (run row36647Orientation.signs 4 0xa45242a6a4968694)) = box36647_3_gram20_run0 := by decide +kernel

private theorem box36647_3_gram20_run : box36647_3_gram19_left.bind (run row36647Orientation.signs 4 0xa45242a6a4968694) = box36647_3_gram20_run0 :=
  box36647_3_gram20_run0_eq

private def box36647_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram20_run0 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram20_left : Option (Grid 11) := box36647_3_gram20_leftRows.map Grid.ofRows
private theorem box36647_3_gram20_left_eq : splitChild? row36647Orientation.signs box36647_3_gram20_run0 0 0 5 6 (67299320061414) false = box36647_3_gram20_left := by decide +kernel

private def box36647_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram20_run0 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram20_right : Option (Grid 11) := box36647_3_gram20_rightRows.map Grid.ofRows
private theorem box36647_3_gram20_right_eq : splitChild? row36647Orientation.signs box36647_3_gram20_run0 0 0 5 6 (67299320061414) true = box36647_3_gram20_right := by decide +kernel

private def box36647_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram20_left.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a68654312032105021312085a6216586a461949154a465a265426595646152))).map Grid.toRows)
private def box36647_3_gram21_run0 : Option (Grid 11) := box36647_3_gram21_run0Rows.map Grid.ofRows
private theorem box36647_3_gram21_run0_eq : (box36647_3_gram20_left.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a68654312032105021312085a6216586a461949154a465a265426595646152)) = box36647_3_gram21_run0 := by decide +kernel

private def box36647_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram21_run0.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a68654312032105021312085a62165))).map Grid.toRows)
private def box36647_3_gram21_run8 : Option (Grid 11) := box36647_3_gram21_run8Rows.map Grid.ofRows
private theorem box36647_3_gram21_run8_eq : (box36647_3_gram21_run0.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a68654312032105021312085a62165)) = box36647_3_gram21_run8 := by decide +kernel

private def box36647_3_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram21_run8.bind (run row36647Orientation.signs 7 0x85a68654321085a6865431203210))).map Grid.toRows)
private def box36647_3_gram21_run16 : Option (Grid 11) := box36647_3_gram21_run16Rows.map Grid.ofRows
private theorem box36647_3_gram21_run16_eq : (box36647_3_gram21_run8.bind (run row36647Orientation.signs 7 0x85a68654321085a6865431203210)) = box36647_3_gram21_run16 := by decide +kernel

private theorem box36647_3_gram21_run : box36647_3_gram20_left.bind (run row36647Orientation.signs 23 0x85a68654321085a686543120321085a68654312032105021312085a6216586a461949154a465a265426595646152) = box36647_3_gram21_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a68654321085a686543120321085a68654312032105021312085a6216586a461949154a465a265426595646152 box36647_3_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a68654321085a686543120321085a68654312032105021312085a62165 box36647_3_gram21_run8_eq (box36647_3_gram21_run16_eq))

private def box36647_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram21_run16 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram21_left : Option (Grid 11) := box36647_3_gram21_leftRows.map Grid.ofRows
private theorem box36647_3_gram21_left_eq : splitChild? row36647Orientation.signs box36647_3_gram21_run16 0 0 4 5 (28707957821539) false = box36647_3_gram21_left := by decide +kernel

private def box36647_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram21_run16 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram21_right : Option (Grid 11) := box36647_3_gram21_rightRows.map Grid.ofRows
private theorem box36647_3_gram21_right_eq : splitChild? row36647Orientation.signs box36647_3_gram21_run16 0 0 4 5 (28707957821539) true = box36647_3_gram21_right := by decide +kernel

private def box36647_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram21_left.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a67495a465426595648654925442514051))).map Grid.toRows)
private def box36647_3_gram22_run0 : Option (Grid 11) := box36647_3_gram22_run0Rows.map Grid.ofRows
private theorem box36647_3_gram22_run0_eq : (box36647_3_gram21_left.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a67495a465426595648654925442514051)) = box36647_3_gram22_run0 := by decide +kernel

private def box36647_3_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram22_run0.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a6))).map Grid.toRows)
private def box36647_3_gram22_run8 : Option (Grid 11) := box36647_3_gram22_run8Rows.map Grid.ofRows
private theorem box36647_3_gram22_run8_eq : (box36647_3_gram22_run0.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a6)) = box36647_3_gram22_run8 := by decide +kernel

private def box36647_3_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram22_run8.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a964))).map Grid.toRows)
private def box36647_3_gram22_run16 : Option (Grid 11) := box36647_3_gram22_run16Rows.map Grid.ofRows
private theorem box36647_3_gram22_run16_eq : (box36647_3_gram22_run8.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a964)) = box36647_3_gram22_run16 := by decide +kernel

private def box36647_3_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram22_run16.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a6927676948654765472547154708382738792749280924051))).map Grid.toRows)
private def box36647_3_gram22_run24 : Option (Grid 11) := box36647_3_gram22_run24Rows.map Grid.ofRows
private theorem box36647_3_gram22_run24_eq : (box36647_3_gram22_run16.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a6927676948654765472547154708382738792749280924051)) = box36647_3_gram22_run24 := by decide +kernel

private def box36647_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram22_run24.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a69276769486547654))).map Grid.toRows)
private def box36647_3_gram22_run32 : Option (Grid 11) := box36647_3_gram22_run32Rows.map Grid.ofRows
private theorem box36647_3_gram22_run32_eq : (box36647_3_gram22_run24.bind (run row36647Orientation.signs 8 0x1075507471547083807374928092907240729842874290417021712082a69276769486547654)) = box36647_3_gram22_run32 := by decide +kernel

private def box36647_3_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram22_run32.bind (run row36647Orientation.signs 8 0x10755074715470838073749280929072407298428742))).map Grid.toRows)
private def box36647_3_gram22_run40 : Option (Grid 11) := box36647_3_gram22_run40Rows.map Grid.ofRows
private theorem box36647_3_gram22_run40_eq : (box36647_3_gram22_run32.bind (run row36647Orientation.signs 8 0x10755074715470838073749280929072407298428742)) = box36647_3_gram22_run40 := by decide +kernel

private def box36647_3_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram22_run40.bind (run row36647Orientation.signs 3 0x107550747154))).map Grid.toRows)
private def box36647_3_gram22_run48 : Option (Grid 11) := box36647_3_gram22_run48Rows.map Grid.ofRows
private theorem box36647_3_gram22_run48_eq : (box36647_3_gram22_run40.bind (run row36647Orientation.signs 3 0x107550747154)) = box36647_3_gram22_run48 := by decide +kernel

private theorem box36647_3_gram22_run : box36647_3_gram21_left.bind (run row36647Orientation.signs 51 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a67495a465426595648654925442514051) = box36647_3_gram22_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a67495a465426595648654925442514051 box36647_3_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a6 box36647_3_gram22_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a964 box36647_3_gram22_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x1075507471547083807374928092907240729842874290417021712082a6927676948654765472547154708382738792749280924051 box36647_3_gram22_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x1075507471547083807374928092907240729842874290417021712082a69276769486547654 box36647_3_gram22_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x10755074715470838073749280929072407298428742 box36647_3_gram22_run40_eq (box36647_3_gram22_run48_eq))))))

def box36647_3_gram22 : Tree 11 := .close 51 0x1075507471547083807374928092907240729842874290417021712082a692767694865476547254715470838273879274928092405190418041502185a692a682a6a984a96498648654725491542154749285a681a67495a465426595648654925442514051
private theorem box36647_3_gram22_checked : box36647_3_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram22_run (by decide +kernel)

private def box36647_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram21_right.bind (run row36647Orientation.signs 8 0x21303284318482734372874282a681a68654725474929254725421547492749542659564925461544251))).map Grid.toRows)
private def box36647_3_gram23_run0 : Option (Grid 11) := box36647_3_gram23_run0Rows.map Grid.ofRows
private theorem box36647_3_gram23_run0_eq : (box36647_3_gram21_right.bind (run row36647Orientation.signs 8 0x21303284318482734372874282a681a68654725474929254725421547492749542659564925461544251)) = box36647_3_gram23_run0 := by decide +kernel

private def box36647_3_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram23_run0.bind (run row36647Orientation.signs 8 0x21303284318482734372874282a681a686547254749292547254))).map Grid.toRows)
private def box36647_3_gram23_run8 : Option (Grid 11) := box36647_3_gram23_run8Rows.map Grid.ofRows
private theorem box36647_3_gram23_run8_eq : (box36647_3_gram23_run0.bind (run row36647Orientation.signs 8 0x21303284318482734372874282a681a686547254749292547254)) = box36647_3_gram23_run8 := by decide +kernel

private def box36647_3_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram23_run8.bind (run row36647Orientation.signs 5 0x21303284318482734372))).map Grid.toRows)
private def box36647_3_gram23_run16 : Option (Grid 11) := box36647_3_gram23_run16Rows.map Grid.ofRows
private theorem box36647_3_gram23_run16_eq : (box36647_3_gram23_run8.bind (run row36647Orientation.signs 5 0x21303284318482734372)) = box36647_3_gram23_run16 := by decide +kernel

private theorem box36647_3_gram23_run : box36647_3_gram21_right.bind (run row36647Orientation.signs 21 0x21303284318482734372874282a681a68654725474929254725421547492749542659564925461544251) = box36647_3_gram23_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x21303284318482734372874282a681a68654725474929254725421547492749542659564925461544251 box36647_3_gram23_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x21303284318482734372874282a681a686547254749292547254 box36647_3_gram23_run8_eq (box36647_3_gram23_run16_eq))

def box36647_3_gram23 : Tree 11 := .close 21 0x21303284318482734372874282a681a68654725474929254725421547492749542659564925461544251
private theorem box36647_3_gram23_checked : box36647_3_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram23_run (by decide +kernel)

def box36647_3_gram21 : Tree 11 := .split 23 0x85a68654321085a686543120321085a68654312032105021312085a6216586a461949154a465a265426595646152 4 5 (28707957821539) box36647_3_gram22 box36647_3_gram23
private theorem box36647_3_gram21_checked : box36647_3_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram21_run box36647_3_gram21_left_eq box36647_3_gram21_right_eq box36647_3_gram22_checked box36647_3_gram23_checked

private def box36647_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram20_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a686543120321085a68654312085a686a443a8a465a265216561546152))).map Grid.toRows)
private def box36647_3_gram24_run0 : Option (Grid 11) := box36647_3_gram24_run0Rows.map Grid.ofRows
private theorem box36647_3_gram24_run0_eq : (box36647_3_gram20_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a686543120321085a68654312085a686a443a8a465a265216561546152)) = box36647_3_gram24_run0 := by decide +kernel

private def box36647_3_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram24_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a686543120321085a686543120))).map Grid.toRows)
private def box36647_3_gram24_run8 : Option (Grid 11) := box36647_3_gram24_run8Rows.map Grid.ofRows
private theorem box36647_3_gram24_run8_eq : (box36647_3_gram24_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654321085a686543120321085a686543120)) = box36647_3_gram24_run8 := by decide +kernel

private def box36647_3_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram24_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_3_gram24_run16 : Option (Grid 11) := box36647_3_gram24_run16Rows.map Grid.ofRows
private theorem box36647_3_gram24_run16_eq : (box36647_3_gram24_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_3_gram24_run16 := by decide +kernel

private theorem box36647_3_gram24_run : box36647_3_gram20_right.bind (run row36647Orientation.signs 20 0x85a6865485a68654321085a686543120321085a68654312085a686a443a8a465a265216561546152) = box36647_3_gram24_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a6865485a68654321085a686543120321085a68654312085a686a443a8a465a265216561546152 box36647_3_gram24_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865485a68654321085a686543120321085a686543120 box36647_3_gram24_run8_eq (box36647_3_gram24_run16_eq))

private def box36647_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram24_run16 0 0 4 5 (28707957821539) false).map Grid.toRows)
private def box36647_3_gram24_left : Option (Grid 11) := box36647_3_gram24_leftRows.map Grid.ofRows
private theorem box36647_3_gram24_left_eq : splitChild? row36647Orientation.signs box36647_3_gram24_run16 0 0 4 5 (28707957821539) false = box36647_3_gram24_left := by decide +kernel

private def box36647_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram24_run16 0 0 4 5 (28707957821539) true).map Grid.toRows)
private def box36647_3_gram24_right : Option (Grid 11) := box36647_3_gram24_rightRows.map Grid.ofRows
private theorem box36647_3_gram24_right_eq : splitChild? row36647Orientation.signs box36647_3_gram24_run16 0 0 4 5 (28707957821539) true = box36647_3_gram24_right := by decide +kernel

private def box36647_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram24_left.bind (run row36647Orientation.signs 8 0x321032843184827343728165875472548792749285a692a682a6a9849864865485a6a465426586544251))).map Grid.toRows)
private def box36647_3_gram25_run0 : Option (Grid 11) := box36647_3_gram25_run0Rows.map Grid.ofRows
private theorem box36647_3_gram25_run0_eq : (box36647_3_gram24_left.bind (run row36647Orientation.signs 8 0x321032843184827343728165875472548792749285a692a682a6a9849864865485a6a465426586544251)) = box36647_3_gram25_run0 := by decide +kernel

private def box36647_3_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram25_run0.bind (run row36647Orientation.signs 8 0x321032843184827343728165875472548792749285a692a682a6))).map Grid.toRows)
private def box36647_3_gram25_run8 : Option (Grid 11) := box36647_3_gram25_run8Rows.map Grid.ofRows
private theorem box36647_3_gram25_run8_eq : (box36647_3_gram25_run0.bind (run row36647Orientation.signs 8 0x321032843184827343728165875472548792749285a692a682a6)) = box36647_3_gram25_run8 := by decide +kernel

private def box36647_3_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram25_run8.bind (run row36647Orientation.signs 5 0x32103284318482734372))).map Grid.toRows)
private def box36647_3_gram25_run16 : Option (Grid 11) := box36647_3_gram25_run16Rows.map Grid.ofRows
private theorem box36647_3_gram25_run16_eq : (box36647_3_gram25_run8.bind (run row36647Orientation.signs 5 0x32103284318482734372)) = box36647_3_gram25_run16 := by decide +kernel

private theorem box36647_3_gram25_run : box36647_3_gram24_left.bind (run row36647Orientation.signs 21 0x321032843184827343728165875472548792749285a692a682a6a9849864865485a6a465426586544251) = box36647_3_gram25_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x321032843184827343728165875472548792749285a692a682a6a9849864865485a6a465426586544251 box36647_3_gram25_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x321032843184827343728165875472548792749285a692a682a6 box36647_3_gram25_run8_eq (box36647_3_gram25_run16_eq))

def box36647_3_gram25 : Tree 11 := .close 21 0x321032843184827343728165875472548792749285a692a682a6a9849864865485a6a465426586544251
private theorem box36647_3_gram25_checked : box36647_3_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram25_run (by decide +kernel)

private def box36647_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram24_right.bind (run row36647Orientation.signs 8 0x80414051502192549154215481a64265956461544251))).map Grid.toRows)
private def box36647_3_gram26_run0 : Option (Grid 11) := box36647_3_gram26_run0Rows.map Grid.ofRows
private theorem box36647_3_gram26_run0_eq : (box36647_3_gram24_right.bind (run row36647Orientation.signs 8 0x80414051502192549154215481a64265956461544251)) = box36647_3_gram26_run0 := by decide +kernel

private def box36647_3_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram26_run0.bind (run row36647Orientation.signs 3 0x804140515021))).map Grid.toRows)
private def box36647_3_gram26_run8 : Option (Grid 11) := box36647_3_gram26_run8Rows.map Grid.ofRows
private theorem box36647_3_gram26_run8_eq : (box36647_3_gram26_run0.bind (run row36647Orientation.signs 3 0x804140515021)) = box36647_3_gram26_run8 := by decide +kernel

private theorem box36647_3_gram26_run : box36647_3_gram24_right.bind (run row36647Orientation.signs 11 0x80414051502192549154215481a64265956461544251) = box36647_3_gram26_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x80414051502192549154215481a64265956461544251 box36647_3_gram26_run0_eq (box36647_3_gram26_run8_eq)

private def box36647_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram26_run8 0 0 5 6 (80163107474706) false).map Grid.toRows)
private def box36647_3_gram26_left : Option (Grid 11) := box36647_3_gram26_leftRows.map Grid.ofRows
private theorem box36647_3_gram26_left_eq : splitChild? row36647Orientation.signs box36647_3_gram26_run8 0 0 5 6 (80163107474706) false = box36647_3_gram26_left := by decide +kernel

private def box36647_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram26_run8 0 0 5 6 (80163107474706) true).map Grid.toRows)
private def box36647_3_gram26_right : Option (Grid 11) := box36647_3_gram26_rightRows.map Grid.ofRows
private theorem box36647_3_gram26_right_eq : splitChild? row36647Orientation.signs box36647_3_gram26_run8 0 0 5 6 (80163107474706) true = box36647_3_gram26_right := by decide +kernel

private def box36647_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram26_left.bind (run row36647Orientation.signs 8 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a2654265a165819495649164865461546152))).map Grid.toRows)
private def box36647_3_gram27_run0 : Option (Grid 11) := box36647_3_gram27_run0Rows.map Grid.ofRows
private theorem box36647_3_gram27_run0_eq : (box36647_3_gram26_left.bind (run row36647Orientation.signs 8 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a2654265a165819495649164865461546152)) = box36647_3_gram27_run0 := by decide +kernel

private def box36647_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram27_run0.bind (run row36647Orientation.signs 8 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a265))).map Grid.toRows)
private def box36647_3_gram27_run8 : Option (Grid 11) := box36647_3_gram27_run8Rows.map Grid.ofRows
private theorem box36647_3_gram27_run8_eq : (box36647_3_gram27_run0.bind (run row36647Orientation.signs 8 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a265)) = box36647_3_gram27_run8 := by decide +kernel

private def box36647_3_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram27_run8.bind (run row36647Orientation.signs 8 0x97427432435153413120539792a6a9849384327498647254))).map Grid.toRows)
private def box36647_3_gram27_run16 : Option (Grid 11) := box36647_3_gram27_run16Rows.map Grid.ofRows
private theorem box36647_3_gram27_run16_eq : (box36647_3_gram27_run8.bind (run row36647Orientation.signs 8 0x97427432435153413120539792a6a9849384327498647254)) = box36647_3_gram27_run16 := by decide +kernel

private def box36647_3_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram27_run16.bind (run row36647Orientation.signs 4 0x9742743243515341))).map Grid.toRows)
private def box36647_3_gram27_run24 : Option (Grid 11) := box36647_3_gram27_run24Rows.map Grid.ofRows
private theorem box36647_3_gram27_run24_eq : (box36647_3_gram27_run16.bind (run row36647Orientation.signs 4 0x9742743243515341)) = box36647_3_gram27_run24 := by decide +kernel

private theorem box36647_3_gram27_run : box36647_3_gram26_left.bind (run row36647Orientation.signs 28 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a2654265a165819495649164865461546152) = box36647_3_gram27_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a2654265a165819495649164865461546152 box36647_3_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a265 box36647_3_gram27_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x97427432435153413120539792a6a9849384327498647254 box36647_3_gram27_run16_eq (box36647_3_gram27_run24_eq)))

def box36647_3_gram27 : Tree 11 := .close 28 0x97427432435153413120539792a6a984938432749864725474924382a452821082a681a67495a2654265a165819495649164865461546152
private theorem box36647_3_gram27_checked : box36647_3_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram27_run (by decide +kernel)

private def box36647_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram26_right.bind (run row36647Orientation.signs 8 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694819498649164615464526152a0526052))).map Grid.toRows)
private def box36647_3_gram28_run0 : Option (Grid 11) := box36647_3_gram28_run0Rows.map Grid.ofRows
private theorem box36647_3_gram28_run0_eq : (box36647_3_gram26_right.bind (run row36647Orientation.signs 8 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694819498649164615464526152a0526052)) = box36647_3_gram28_run0 := by decide +kernel

private def box36647_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram28_run0.bind (run row36647Orientation.signs 8 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694))).map Grid.toRows)
private def box36647_3_gram28_run8 : Option (Grid 11) := box36647_3_gram28_run8Rows.map Grid.ofRows
private theorem box36647_3_gram28_run8_eq : (box36647_3_gram28_run0.bind (run row36647Orientation.signs 8 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694)) = box36647_3_gram28_run8 := by decide +kernel

private def box36647_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram28_run8.bind (run row36647Orientation.signs 8 0x40a8a098a986408598648054504286a190a14081a06140519041a0215021))).map Grid.toRows)
private def box36647_3_gram28_run16 : Option (Grid 11) := box36647_3_gram28_run16Rows.map Grid.ofRows
private theorem box36647_3_gram28_run16_eq : (box36647_3_gram28_run8.bind (run row36647Orientation.signs 8 0x40a8a098a986408598648054504286a190a14081a06140519041a0215021)) = box36647_3_gram28_run16 := by decide +kernel

private def box36647_3_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram28_run16.bind (run row36647Orientation.signs 7 0x40a8a098a9864085986480545042))).map Grid.toRows)
private def box36647_3_gram28_run24 : Option (Grid 11) := box36647_3_gram28_run24Rows.map Grid.ofRows
private theorem box36647_3_gram28_run24_eq : (box36647_3_gram28_run16.bind (run row36647Orientation.signs 7 0x40a8a098a9864085986480545042)) = box36647_3_gram28_run24 := by decide +kernel

private theorem box36647_3_gram28_run : box36647_3_gram26_right.bind (run row36647Orientation.signs 31 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694819498649164615464526152a0526052) = box36647_3_gram28_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694819498649164615464526152a0526052 box36647_3_gram28_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694 box36647_3_gram28_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a098a986408598648054504286a190a14081a06140519041a0215021 box36647_3_gram28_run16_eq (box36647_3_gram28_run24_eq)))

def box36647_3_gram28 : Tree 11 := .close 31 0x40a8a098a986408598648054504286a190a14081a06140519041a021502185a681a621a6a465a2654265a1658694819498649164615464526152a0526052
private theorem box36647_3_gram28_checked : box36647_3_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram28_run (by decide +kernel)

def box36647_3_gram26 : Tree 11 := .split 11 0x80414051502192549154215481a64265956461544251 5 6 (80163107474706) box36647_3_gram27 box36647_3_gram28
private theorem box36647_3_gram26_checked : box36647_3_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram26_run box36647_3_gram26_left_eq box36647_3_gram26_right_eq box36647_3_gram27_checked box36647_3_gram28_checked

def box36647_3_gram24 : Tree 11 := .split 20 0x85a6865485a68654321085a686543120321085a68654312085a686a443a8a465a265216561546152 4 5 (28707957821539) box36647_3_gram25 box36647_3_gram26
private theorem box36647_3_gram24_checked : box36647_3_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram24_run box36647_3_gram24_left_eq box36647_3_gram24_right_eq box36647_3_gram25_checked box36647_3_gram26_checked

def box36647_3_gram20 : Tree 11 := .split 4 0xa45242a6a4968694 5 6 (67299320061414) box36647_3_gram21 box36647_3_gram24
private theorem box36647_3_gram20_checked : box36647_3_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram20_run box36647_3_gram20_left_eq box36647_3_gram20_right_eq box36647_3_gram21_checked box36647_3_gram24_checked

private def box36647_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram19_right.bind (run row36647Orientation.signs 8 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6a46561949154a452312042a698649564))).map Grid.toRows)
private def box36647_3_gram29_run0 : Option (Grid 11) := box36647_3_gram29_run0Rows.map Grid.ofRows
private theorem box36647_3_gram29_run0_eq : (box36647_3_gram19_right.bind (run row36647Orientation.signs 8 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6a46561949154a452312042a698649564)) = box36647_3_gram29_run0 := by decide +kernel

private def box36647_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram29_run0.bind (run row36647Orientation.signs 8 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6))).map Grid.toRows)
private def box36647_3_gram29_run8 : Option (Grid 11) := box36647_3_gram29_run8Rows.map Grid.ofRows
private theorem box36647_3_gram29_run8_eq : (box36647_3_gram29_run0.bind (run row36647Orientation.signs 8 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6)) = box36647_3_gram29_run8 := by decide +kernel

private def box36647_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram29_run8.bind (run row36647Orientation.signs 8 0x321031203210986486a13120321043a886a48194))).map Grid.toRows)
private def box36647_3_gram29_run16 : Option (Grid 11) := box36647_3_gram29_run16Rows.map Grid.ofRows
private theorem box36647_3_gram29_run16_eq : (box36647_3_gram29_run8.bind (run row36647Orientation.signs 8 0x321031203210986486a13120321043a886a48194)) = box36647_3_gram29_run16 := by decide +kernel

private def box36647_3_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram29_run16.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_3_gram29_run24 : Option (Grid 11) := box36647_3_gram29_run24Rows.map Grid.ofRows
private theorem box36647_3_gram29_run24_eq : (box36647_3_gram29_run16.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_3_gram29_run24 := by decide +kernel

private theorem box36647_3_gram29_run : box36647_3_gram19_right.bind (run row36647Orientation.signs 26 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6a46561949154a452312042a698649564) = box36647_3_gram29_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6a46561949154a452312042a698649564 box36647_3_gram29_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6 box36647_3_gram29_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x321031203210986486a13120321043a886a48194 box36647_3_gram29_run16_eq (box36647_3_gram29_run24_eq)))

private def box36647_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram29_run24 0 0 5 6 (66465600787120) false).map Grid.toRows)
private def box36647_3_gram29_left : Option (Grid 11) := box36647_3_gram29_leftRows.map Grid.ofRows
private theorem box36647_3_gram29_left_eq : splitChild? row36647Orientation.signs box36647_3_gram29_run24 0 0 5 6 (66465600787120) false = box36647_3_gram29_left := by decide +kernel

private def box36647_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram29_run24 0 0 5 6 (66465600787120) true).map Grid.toRows)
private def box36647_3_gram29_right : Option (Grid 11) := box36647_3_gram29_rightRows.map Grid.ofRows
private theorem box36647_3_gram29_right_eq : splitChild? row36647Orientation.signs box36647_3_gram29_run24 0 0 5 6 (66465600787120) true = box36647_3_gram29_right := by decide +kernel

private def box36647_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram29_left.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495a465a265426521658194956491646152))).map Grid.toRows)
private def box36647_3_gram30_run0 : Option (Grid 11) := box36647_3_gram30_run0Rows.map Grid.ofRows
private theorem box36647_3_gram30_run0_eq : (box36647_3_gram29_left.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495a465a265426521658194956491646152)) = box36647_3_gram30_run0 := by decide +kernel

private def box36647_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram30_run0.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495))).map Grid.toRows)
private def box36647_3_gram30_run8 : Option (Grid 11) := box36647_3_gram30_run8Rows.map Grid.ofRows
private theorem box36647_3_gram30_run8_eq : (box36647_3_gram30_run0.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495)) = box36647_3_gram30_run8 := by decide +kernel

private def box36647_3_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram30_run8.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a964986476549254))).map Grid.toRows)
private def box36647_3_gram30_run16 : Option (Grid 11) := box36647_3_gram30_run16Rows.map Grid.ofRows
private theorem box36647_3_gram30_run16_eq : (box36647_3_gram30_run8.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a964986476549254)) = box36647_3_gram30_run16 := by decide +kernel

private def box36647_3_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram30_run16.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a19041))).map Grid.toRows)
private def box36647_3_gram30_run24 : Option (Grid 11) := box36647_3_gram30_run24Rows.map Grid.ofRows
private theorem box36647_3_gram30_run24_eq : (box36647_3_gram30_run16.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a19041)) = box36647_3_gram30_run24 := by decide +kernel

private def box36647_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram30_run24.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286))).map Grid.toRows)
private def box36647_3_gram30_run32 : Option (Grid 11) := box36647_3_gram30_run32Rows.map Grid.ofRows
private theorem box36647_3_gram30_run32_eq : (box36647_3_gram30_run24.bind (run row36647Orientation.signs 8 0x72313270712031203274725471547054708374928092874282a943a89286)) = box36647_3_gram30_run32 := by decide +kernel

private def box36647_3_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram30_run32.bind (run row36647Orientation.signs 7 0x7231327071203120327472547154))).map Grid.toRows)
private def box36647_3_gram30_run40 : Option (Grid 11) := box36647_3_gram30_run40Rows.map Grid.ofRows
private theorem box36647_3_gram30_run40_eq : (box36647_3_gram30_run32.bind (run row36647Orientation.signs 7 0x7231327071203120327472547154)) = box36647_3_gram30_run40 := by decide +kernel

private theorem box36647_3_gram30_run : box36647_3_gram29_left.bind (run row36647Orientation.signs 47 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495a465a265426521658194956491646152) = box36647_3_gram30_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495a465a265426521658194956491646152 box36647_3_gram30_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495 box36647_3_gram30_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a964986476549254 box36647_3_gram30_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a19041 box36647_3_gram30_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x72313270712031203274725471547054708374928092874282a943a89286 box36647_3_gram30_run32_eq (box36647_3_gram30_run40_eq)))))

def box36647_3_gram30 : Tree 11 := .close 47 0x72313270712031203274725471547054708374928092874282a943a89286a3847254827374924372874286a1904182a6749682a58194a9649864765492547254749286a185619251405150217495a465a265426521658194956491646152
private theorem box36647_3_gram30_checked : box36647_3_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram30_run (by decide +kernel)

private def box36647_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram29_right.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a18561925195416541502185a621a6a26542658194916461546152))).map Grid.toRows)
private def box36647_3_gram31_run0 : Option (Grid 11) := box36647_3_gram31_run0Rows.map Grid.ofRows
private theorem box36647_3_gram31_run0_eq : (box36647_3_gram29_right.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a18561925195416541502185a621a6a26542658194916461546152)) = box36647_3_gram31_run0 := by decide +kernel

private def box36647_3_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram31_run0.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a185619251954165415021))).map Grid.toRows)
private def box36647_3_gram31_run8 : Option (Grid 11) := box36647_3_gram31_run8Rows.map Grid.ofRows
private theorem box36647_3_gram31_run8_eq : (box36647_3_gram31_run0.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a185619251954165415021)) = box36647_3_gram31_run8 := by decide +kernel

private def box36647_3_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram31_run8.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a4526452))).map Grid.toRows)
private def box36647_3_gram31_run16 : Option (Grid 11) := box36647_3_gram31_run16Rows.map Grid.ofRows
private theorem box36647_3_gram31_run16_eq : (box36647_3_gram31_run8.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a4526452)) = box36647_3_gram31_run16 := by decide +kernel

private def box36647_3_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram31_run16.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964))).map Grid.toRows)
private def box36647_3_gram31_run24 : Option (Grid 11) := box36647_3_gram31_run24Rows.map Grid.ofRows
private theorem box36647_3_gram31_run24_eq : (box36647_3_gram31_run16.bind (run row36647Orientation.signs 8 0x938293729842821082a982a681a6a2654265806586948194a964)) = box36647_3_gram31_run24 := by decide +kernel

private def box36647_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram31_run24.bind (run row36647Orientation.signs 5 0x938293729842821082a9))).map Grid.toRows)
private def box36647_3_gram31_run32 : Option (Grid 11) := box36647_3_gram31_run32Rows.map Grid.ofRows
private theorem box36647_3_gram31_run32_eq : (box36647_3_gram31_run24.bind (run row36647Orientation.signs 5 0x938293729842821082a9)) = box36647_3_gram31_run32 := by decide +kernel

private theorem box36647_3_gram31_run : box36647_3_gram29_right.bind (run row36647Orientation.signs 37 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a18561925195416541502185a621a6a26542658194916461546152) = box36647_3_gram31_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a18561925195416541502185a621a6a26542658194916461546152 box36647_3_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a185619251954165415021 box36647_3_gram31_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a4526452 box36647_3_gram31_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x938293729842821082a982a681a6a2654265806586948194a964 box36647_3_gram31_run24_eq (box36647_3_gram31_run32_eq))))

def box36647_3_gram31 : Tree 11 := .close 37 0x938293729842821082a982a681a6a2654265806586948194a964986492649164925472547492a45264526152605286a18561925195416541502185a621a6a26542658194916461546152
private theorem box36647_3_gram31_checked : box36647_3_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram31_run (by decide +kernel)

def box36647_3_gram29 : Tree 11 := .split 26 0x321031203210986486a13120321043a886a48194916461526542a4613120321042a621a6a46561949154a452312042a698649564 5 6 (66465600787120) box36647_3_gram30 box36647_3_gram31
private theorem box36647_3_gram29_checked : box36647_3_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram29_run box36647_3_gram29_left_eq box36647_3_gram29_right_eq box36647_3_gram30_checked box36647_3_gram31_checked

def box36647_3_gram19 : Tree 11 := .split 1 0x4251 4 6 (-170209619367750) box36647_3_gram20 box36647_3_gram29
private theorem box36647_3_gram19_checked : box36647_3_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram19_run box36647_3_gram19_left_eq box36647_3_gram19_right_eq box36647_3_gram20_checked box36647_3_gram29_checked

def box36647_3_gram11 : Tree 11 := .split 3 0x615221a66152 4 5 (15844170408247) box36647_3_gram12 box36647_3_gram19
private theorem box36647_3_gram11_checked : box36647_3_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram11_run box36647_3_gram11_left_eq box36647_3_gram11_right_eq box36647_3_gram12_checked box36647_3_gram19_checked

def box36647_3_gram5 : Tree 11 := .split 7 0x21a66194915442a6a49686949564 5 6 (41571745234831) box36647_3_gram6 box36647_3_gram11
theorem box36647_3_gram5_checked : box36647_3_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram5_run box36647_3_gram5_left_eq box36647_3_gram5_right_eq box36647_3_gram6_checked box36647_3_gram11_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
